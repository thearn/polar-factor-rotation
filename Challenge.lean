module

public import Mathlib

/-!
# First-order rotation of the polar factor under two-sided perturbation

For an invertible real matrix `Y` the polar factor is the orthogonal matrix `Q` with `Y = Q H`,
`H` symmetric positive definite. This file states:

* that `polarFactor Y = Y (Yᵀ Y)^(-1/2)` is that factor, and is the only one;
* the derivative of the polar factor along any path differentiable at one point, in closed form
  in a singular value decomposition `U diag(s) Vᵀ` of the base point;
* the resulting law for a two-sided perturbation `F(a) X G(a)` with symmetric generators
  `F'(0) = -A`, `G'(0) = -B`: the polar factor turns at the rate
  `U Ω Vᵀ`, `Ω_ij = ((UᵀAU)_ij - (VᵀBV)_ij) (s_i - s_j) / (s_i + s_j)`;
* consequences: a bound on the rate that is free of the singular values; no first-order
  rotation when `A Q = Q B` for the polar factor `Q` of `X`, or when all singular values of `X`
  are equal;
* the same law for a wide matrix of full row rank, where the block of the polar factor outside
  the row space of `X` turns at a rate that does not involve the singular values.

All statements are entrywise in `HasDerivAt`, so no matrix norm has to be chosen.
-/

@[expose] public section

open Matrix NormedSpace
open scoped MatrixOrder

namespace PolarRotation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The polar factor -/

/-- The polar factor `Y (Yᵀ Y)^(-1/2)` of a real square matrix. `CFC.sqrt` is the positive
semidefinite square root; the definition is meaningful when `Y` is invertible. -/
noncomputable def polarFactor (Y : Matrix n n ℝ) : Matrix n n ℝ :=
  Y * (CFC.sqrt (Yᵀ * Y))⁻¹

/-- The polar factor `(Y Yᵀ)^(-1/2) Y` of a real wide matrix (`n` rows, `m` columns). It is
meaningful when `Y` has full row rank, that is, when `v ↦ v ᵥ* Y` is injective. -/
noncomputable def polarWide {m : Type*} [Fintype m] (Y : Matrix n m ℝ) : Matrix n m ℝ :=
  (CFC.sqrt (Y * Yᵀ))⁻¹ * Y

/-- The polar factor of an invertible matrix is orthogonal. -/
theorem polarFactor_orthogonal {Y : Matrix n n ℝ} (hY : IsUnit Y) :
    (polarFactor Y)ᵀ * polarFactor Y = 1 := by
  sorry

/-- The other factor `Qᵀ Y` of an invertible matrix `Y` is positive definite (in particular
symmetric), so `Y = Q (Qᵀ Y)` is the polar decomposition. -/
theorem polarFactor_posDef {Y : Matrix n n ℝ} (hY : IsUnit Y) :
    ((polarFactor Y)ᵀ * Y).PosDef := by
  sorry

/-- Uniqueness: an orthogonal `Q` with `Qᵀ Y` positive semidefinite is the polar factor of the
invertible matrix `Y`. -/
theorem polarFactor_unique {Y Q : Matrix n n ℝ} (hY : IsUnit Y) (hQ : Qᵀ * Q = 1)
    (hH : (Qᵀ * Y).PosSemidef) : Q = polarFactor Y := by
  sorry

/-- The wide polar factor of a matrix of full row rank has orthonormal rows. -/
theorem polarWide_orthonormal {m : Type*} [Fintype m] [DecidableEq m] {Y : Matrix n m ℝ}
    (hY : Function.Injective Y.vecMul) : polarWide Y * (polarWide Y)ᵀ = 1 := by
  sorry

/-! ## The derivative of the polar factor -/

/-- The skew matrix `Ω_ij = (K_ij - K_ji) / (s_i + s_j)`: the solution of
`Ω diag(s) + diag(s) Ω = K - Kᵀ`. -/
noncomputable def skewPart (s : n → ℝ) (K : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => (K i j - K j i) / (s i + s j)

/-- **Derivative of the polar factor.** Let `Y` be a path of real square matrices with
`Y 0 = U diag(s) Vᵀ`, where `U`, `V` are orthogonal and `s > 0`, and let `Y` be differentiable at
`0` with derivative `K` (entry by entry). Then the polar factor of `Y a` is differentiable at
`a = 0`, with derivative `U Ω Vᵀ`, `Ω_ij = ((UᵀKV)_ij - (UᵀKV)_ji) / (s_i + s_j)`.

Nothing is assumed about `Y a` for `a ≠ 0`, and differentiability of the polar factor is a
conclusion, not a hypothesis. -/
theorem hasDerivAt_polarFactor (s : n → ℝ) (hs : ∀ i, 0 < s i) {U V K : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {Y : ℝ → Matrix n n ℝ}
    (hY0 : Y 0 = U * diagonal s * Vᵀ)
    (hY : ∀ i j, HasDerivAt (fun a => Y a i j) (K i j) 0) (i j : n) :
    HasDerivAt (fun a => polarFactor (Y a) i j) ((U * skewPart s (Uᵀ * K * V) * Vᵀ) i j) 0 := by
  sorry

/-! ## Two-sided perturbation -/

/-- The rotation rate of the polar factor under a two-sided perturbation with symmetric
generators `A` (left) and `B` (right), in the singular basis:
`Ω_ij = (A_ij - B_ij) (s_i - s_j) / (s_i + s_j)`. -/
noncomputable def rotation (s : n → ℝ) (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => (A i j - B i j) * (s i - s j) / (s i + s j)

/-- The rotation rate is skew when the generators are symmetric. -/
theorem rotation_transpose (s : n → ℝ) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (rotation s A B)ᵀ = -rotation s A B := by
  sorry

/-- Each entry of the rotation rate is bounded by the corresponding entry of `A - B`, whatever
the singular values: `|Ω_ij| ≤ |A_ij - B_ij|`. -/
theorem abs_rotation_le (s : n → ℝ) (hs : ∀ i, 0 < s i) (A B : Matrix n n ℝ) (i j : n) :
    |rotation s A B i j| ≤ |A i j - B i j| := by
  sorry

/-- **Rotation law.** Let `X = U diag(s) Vᵀ` with `U`, `V` orthogonal and `s > 0`. Let `F`, `G`
be paths of square matrices with `F 0 = G 0 = 1`, differentiable at `0` with derivatives `-A` and
`-B` (entry by entry), `A` and `B` symmetric. Then the polar factor of `F a * X * G a` has
derivative `U * rotation s (UᵀAU) (VᵀBV) * Vᵀ` at `a = 0`. -/
theorem polarFactor_rotation (s : n → ℝ) (hs : ∀ i, 0 < s i) {U V A B : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hA : A.IsSymm) (hB : B.IsSymm)
    {F G : ℝ → Matrix n n ℝ} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : ∀ i j, HasDerivAt (fun a => F a i j) (-A i j) 0)
    (hG : ∀ i j, HasDerivAt (fun a => G a i j) (-B i j) 0) (i j : n) :
    HasDerivAt (fun a => polarFactor (F a * (U * diagonal s * Vᵀ) * G a) i j)
      ((U * rotation s (Uᵀ * A * U) (Vᵀ * B * V) * Vᵀ) i j) 0 := by
  sorry

/-- The rotation law for the exponential families `F a = exp(-a A)`, `G a = exp(-a B)`. -/
theorem polarFactor_rotation_exp (s : n → ℝ) (hs : ∀ i, 0 < s i) {U V A B : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hA : A.IsSymm) (hB : B.IsSymm) (i j : n) :
    HasDerivAt
      (fun a : ℝ => polarFactor (exp (a • (-A)) * (U * diagonal s * Vᵀ) * exp (a • (-B))) i j)
      ((U * rotation s (Uᵀ * A * U) (Vᵀ * B * V) * Vᵀ) i j) 0 := by
  sorry

/-- **No rotation for intertwined generators.** If `A Q = Q B` for the polar factor `Q` of the
invertible matrix `X` (for instance `A = f(X Xᵀ)` and `B = f(Xᵀ X)` for one function `f`), the
polar factor of `F a * X * G a` has zero derivative at `a = 0`. -/
theorem polarFactor_rotation_eq_zero_of_intertwined {X A B : Matrix n n ℝ} (hX : IsUnit X)
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A * polarFactor X = polarFactor X * B)
    {F G : ℝ → Matrix n n ℝ} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : ∀ i j, HasDerivAt (fun a => F a i j) (-A i j) 0)
    (hG : ∀ i j, HasDerivAt (fun a => G a i j) (-B i j) 0) (i j : n) :
    HasDerivAt (fun a => polarFactor (F a * X * G a) i j) 0 0 := by
  sorry

/-- **No rotation at a multiple of an orthogonal matrix.** If `X = c W` with `c > 0` and `W`
orthogonal, the polar factor of `F a * X * G a` has zero derivative at `a = 0`, for any symmetric
generators. -/
theorem polarFactor_rotation_eq_zero_of_orthogonal {W A B : Matrix n n ℝ} {c : ℝ} (hc : 0 < c)
    (hW : Wᵀ * W = 1) (hA : A.IsSymm) (hB : B.IsSymm)
    {F G : ℝ → Matrix n n ℝ} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : ∀ i j, HasDerivAt (fun a => F a i j) (-A i j) 0)
    (hG : ∀ i j, HasDerivAt (fun a => G a i j) (-B i j) 0) (i j : n) :
    HasDerivAt (fun a => polarFactor (F a * (c • W) * G a) i j) 0 0 := by
  sorry

/-! ## Wide matrices of full row rank -/

/-- The rotation rate for a wide matrix in its singular basis `[diag(s), 0]`: on the row space the
square rate with the leading block of `B`; on the complement the block `-B₁₂`, free of `s`. -/
noncomputable def rotationWide {k : Type*} (s : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix (n ⊕ k) (n ⊕ k) ℝ) : Matrix n (n ⊕ k) ℝ :=
  Matrix.fromCols (rotation s A (B.submatrix Sum.inl Sum.inl))
    (Matrix.of fun i j => -B (Sum.inl i) (Sum.inr j))

/-- **Rotation law, wide case.** Let `X = U [diag(s), 0] Vᵀ` be `n × (n + k)` with `U`, `V`
orthogonal and `s > 0`. Let `F` (`n × n`) and `G` (`(n + k) × (n + k)`) be paths with
`F 0 = G 0 = 1`, differentiable at `0` with derivatives `-A`, `-B` (entry by entry), `A` and `B`
symmetric. Then the wide polar factor of `F a * X * G a` has derivative
`U * rotationWide s (UᵀAU) (VᵀBV) * Vᵀ` at `a = 0`. -/
theorem polarWide_rotation {k : Type*} [Fintype k] [DecidableEq k] (s : n → ℝ)
    (hs : ∀ i, 0 < s i) {U A : Matrix n n ℝ} {V B : Matrix (n ⊕ k) (n ⊕ k) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hA : A.IsSymm) (hB : B.IsSymm)
    {F : ℝ → Matrix n n ℝ} {G : ℝ → Matrix (n ⊕ k) (n ⊕ k) ℝ} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : ∀ i j, HasDerivAt (fun a => F a i j) (-A i j) 0)
    (hG : ∀ i j, HasDerivAt (fun a => G a i j) (-B i j) 0) (i : n) (j : n ⊕ k) :
    HasDerivAt
      (fun a => polarWide (F a * (U * Matrix.fromCols (diagonal s) (0 : Matrix n k ℝ) * Vᵀ) * G a)
        i j)
      ((U * rotationWide s (Uᵀ * A * U) (Vᵀ * B * V) * Vᵀ) i j) 0 := by
  sorry

end PolarRotation
