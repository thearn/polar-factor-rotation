# First-order rotation of the polar factor under two-sided perturbation

A Lean 4 formalization, over Mathlib, of the derivative of the orthogonal polar factor of a real
matrix and of its closed form for two-sided perturbations.

## Setting

Every invertible real matrix has a unique polar decomposition `X = Q H` with `Q` orthogonal and `H`
symmetric positive definite; `Q = X (Xᵀ X)^(-1/2)` is the polar factor. If `X = U diag(s) Vᵀ` is a
singular value decomposition (`U`, `V` orthogonal, `s > 0`), then `Q = U Vᵀ`.

## Results

1. **The definition.** `polarFactor X = X (Xᵀ X)^(-1/2)` is orthogonal, `Qᵀ X` is positive
   definite, and an orthogonal `Q` with `Qᵀ X` positive semidefinite equals `polarFactor X`.

2. **Derivative of the polar factor.** Let `Y(a)` be a path of square matrices with
   `Y(0) = U diag(s) Vᵀ`, differentiable at `a = 0` with derivative `K`. Then `polarFactor (Y(a))` is
   differentiable at `0`, with derivative

       U Ω Vᵀ,    Ω_ij = ((Uᵀ K V)_ij - (Uᵀ K V)_ji) / (s_i + s_j).

   Differentiability of the polar factor is a conclusion. Nothing is assumed about `Y(a)` for
   `a ≠ 0` (it is invertible near `0` by continuity). The formula itself is known: it is the
   solution in components of the Lyapunov equation `W H + H W = Qᵀ K - Kᵀ Q` for `W = Qᵀ Q'`, given
   by Gawlik and Leok (2016, Section 5), who attribute it to Kenney and Laub (1991). What is
   formalized here is that formula together with the existence of the derivative under
   differentiability of the path at the single point `a = 0`.

3. **Rotation law.** Let `F(a)`, `G(a)` be paths of square matrices with `F(0) = G(0) = I`,
   differentiable at `0` with `F'(0) = -A`, `G'(0) = -B`, where `A` and `B` are symmetric. Then the
   polar factor of `F(a) X G(a)` has derivative

       U Ω Vᵀ,    Ω_ij = ((Uᵀ A U)_ij - (Vᵀ B V)_ij) (s_i - s_j) / (s_i + s_j)

   at `a = 0`. The exponential families `F(a) = exp(-a A)`, `G(a) = exp(-a B)` are a special case.
   This is the formula of item 2 evaluated at `K = -(A X + X B)`, where it factors.
   The same rate is the first-order limit of the exact perturbation equation (11) of Li (1997)
   for a multiplicative perturbation, written in components; Li does not state the limit.
   The rate `Ω` is skew. Each entry is the difference of the two generators, seen in the singular
   bases, weighted by the relative gap `(s_i - s_j) / (s_i + s_j)` of the two singular values
   involved.

4. **A bound free of the singular values.** `|Ω_ij| ≤ |(Uᵀ A U)_ij - (Vᵀ B V)_ij|` for every
   `i`, `j`, since `|s_i - s_j| ≤ s_i + s_j`. This is a first-order, entrywise form of the
   independence from the singular values in Li's relative perturbation bounds for multiplicative
   perturbations of the polar factor (1997).

5. **Two cases with no rotation.**
   * If `A Q = Q B` for the polar factor `Q` of `X`, the derivative is zero. This holds in
     particular for `A = f(X Xᵀ)`, `B = f(Xᵀ X)` with one function `f`.
   * If `X = c W` with `c > 0` and `W` orthogonal, the derivative is zero for all symmetric `A`,
     `B`.

   These are first-order statements for general symmetric generators. For two-sided positive
   diagonal scalings, Caruso (2026, Proposition 1) gives an exact criterion for the polar factor
   to be unchanged; linearised in the square case, its condition is `Ω = 0`.

6. **Wide matrices.** For an `n × (n + k)` matrix of full row rank the polar factor is
   `(X Xᵀ)^(-1/2) X`, with orthonormal rows. With `X = U [diag(s), 0] Vᵀ`, the derivative of the
   polar factor of `F(a) X G(a)` is `U [Ω, -B̃₁₂] Vᵀ`, where `B̃ = Vᵀ B V`, `Ω` is the square rate
   above with the leading `n × n` block of `B̃`, and `B̃₁₂` is its off-diagonal block. The part of
   the polar factor outside the row space of `X` therefore turns at a rate that does not involve
   the singular values. The complement block is the term `E H^(-1)` of Gawlik and Leok
   (Lemma 6) evaluated on the two-sided path.

All derivative statements are entrywise (`HasDerivAt` of each matrix entry), so they do not depend
on a choice of matrix norm.

## Files

* `Challenge.lean`: definitions and statements; imports Mathlib only.
* `Solution.lean`: the proofs. Existence of the derivative uses smoothness of the matrix square
  root on the positive definite matrices, from the Tau Ceti library.
* `comparator.json`: the theorems compared, under the axioms `propext`, `Quot.sound`,
  `Classical.choice`.

## Building

    lake build
    lake comparator --config comparator.json

## References

* E. S. Gawlik and M. Leok, Computing the Fréchet derivative of the polar decomposition,
  arXiv:1608.04491 (2016).
* R.-C. Li, Relative perturbation bounds for the unitary polar factor, BIT 37 (1997), 67-75.
* N. Liu, W. Luo and Q. Xu, New multiplicative perturbation bounds for the generalized polar
  decomposition, arXiv:1807.03298 (2018).
* C. Caruso, When Preconditioning Changes Muon's Polar Factor, preprint (2026),
  doi:10.83249/nspf-zr43.
