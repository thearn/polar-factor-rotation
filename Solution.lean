module

public import Mathlib
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Proofs for the rotation of the polar factor

The definitions repeat those of `Challenge.lean`. Existence of the derivative of the polar factor
comes from smoothness of the matrix square root on the positive definite matrices
(`Matrix.contDiffOn_sqrt`); its value comes from differentiating orthogonality and the symmetry of
`Qᵀ Y`.
-/

@[expose] public section

open Matrix NormedSpace
open scoped MatrixOrder

namespace PolarRotation

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def polarFactor (Y : Matrix n n ℝ) : Matrix n n ℝ :=
  Y * (CFC.sqrt (Yᵀ * Y))⁻¹

noncomputable def polarWide {m : Type*} [Fintype m] (Y : Matrix n m ℝ) : Matrix n m ℝ :=
  (CFC.sqrt (Y * Yᵀ))⁻¹ * Y

noncomputable def skewPart (s : n → ℝ) (K : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => (K i j - K j i) / (s i + s j)

noncomputable def rotation (s : n → ℝ) (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => (A i j - B i j) * (s i - s j) / (s i + s j)

noncomputable def rotationWide {k : Type*} (s : n → ℝ) (A : Matrix n n ℝ)
    (B : Matrix (n ⊕ k) (n ⊕ k) ℝ) : Matrix n (n ⊕ k) ℝ :=
  Matrix.fromCols (rotation s A (B.submatrix Sum.inl Sum.inl))
    (Matrix.of fun i j => -B (Sum.inl i) (Sum.inr j))

open scoped ContDiff Matrix.Norms.L2Operator Topology

/-! ## Algebra of the rotation rate -/

/-- First-order change of `F a * diag(s) * G a` at `a = 0`, for generators `At`, `Bt`. -/
def firstOrder (s : n → ℝ) (At Bt : Matrix n n ℝ) : Matrix n n ℝ :=
  -(At * diagonal s + diagonal s * Bt)

/-- `rotation` is skew. -/
theorem rotation_transpose (s : n → ℝ) {At Bt : Matrix n n ℝ} (hA : At.IsSymm) (hB : Bt.IsSymm) :
    (rotation s At Bt)ᵀ = -rotation s At Bt := by
  ext i j
  have h1 := hA.apply i j
  have h2 := hB.apply i j
  simp only [rotation, transpose_apply, of_apply, Matrix.neg_apply]
  rw [h1, h2, add_comm (s j) (s i)]
  ring

/-- `rotation` solves the equation for the polar factor's first-order change. -/
theorem rotation_sylvester (s : n → ℝ) {At Bt : Matrix n n ℝ} (hA : At.IsSymm) (hB : Bt.IsSymm)
    (hs : ∀ i j, s i + s j ≠ 0) :
    rotation s At Bt * diagonal s + diagonal s * rotation s At Bt =
      firstOrder s At Bt - (firstOrder s At Bt)ᵀ := by
  ext i j
  have h1 := hA.apply i j
  have h2 := hB.apply i j
  have h := hs i j
  simp only [rotation, firstOrder, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    transpose_apply, mul_diagonal, diagonal_mul, of_apply]
  rw [h1, h2]
  field_simp
  ring

/-- Diagonal generators give no rotation. -/
theorem rotation_diagonal (s a b : n → ℝ) : rotation s (diagonal a) (diagonal b) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [rotation]
  · simp [rotation, diagonal_apply_ne _ h]

/-- Equal generators on the two sides give no rotation. -/
theorem rotation_eq_zero_of_eq (s : n → ℝ) (At : Matrix n n ℝ) : rotation s At At = 0 := by
  ext i j; simp [rotation]

/-- The rectangular complement: the block of the first-order change that maps the input's null
directions into its range is `diag s * M`, and the polar factor's change on that block is
`diag s⁻¹` times it, so the singular values cancel. -/
theorem complement_cancel {k : Type*} (s : n → ℝ) (hs : ∀ i, s i ≠ 0) (M : Matrix n k ℝ) :
    diagonal (fun i => (s i)⁻¹) * (diagonal s * M) = M := by
  ext i j
  simp [diagonal_mul, hs i]

/-- Uniqueness: in the input's singular basis (input `diag s`, polar factor `1`), let `Z` be the
first-order change of an orthogonal factor `Q` (so `Z` is skew, from `Qᵀ Q = 1`) for which `Qᵀ Y`
stays symmetric (so `Zᵀ * diag s + K` is symmetric, `K` the first-order change of `Y`). Then
`Z = rotation`. Only differentiability of the polar factor is assumed by a user of this lemma. -/
theorem generator_unique (s : n → ℝ) {At Bt Z : Matrix n n ℝ} (hA : At.IsSymm) (hB : Bt.IsSymm)
    (hs : ∀ i j, s i + s j ≠ 0) (hZ : Zᵀ = -Z)
    (hsym : (Zᵀ * diagonal s + firstOrder s At Bt).IsSymm) : Z = rotation s At Bt := by
  ext i j
  have h1 := hA.apply i j
  have h2 := hB.apply i j
  have h := hs i j
  have hz : Z j i = -Z i j := by
    have := congrFun (congrFun hZ i) j
    simpa [transpose_apply] using this
  have e := hsym.apply i j
  simp only [firstOrder, Matrix.add_apply, Matrix.neg_apply, transpose_apply, mul_diagonal,
    diagonal_mul] at e
  rw [h1, h2, hz] at e
  simp only [rotation, of_apply]
  field_simp
  linarith


/-- Entrywise product rule for matrix-valued functions of a real variable. -/
theorem hasDerivAt_mul_entry {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun a => A a i j) (A' i j) x)
    (hB : ∀ i j, HasDerivAt (fun a => B a i j) (B' i j) x) (i j : n) :
    HasDerivAt (fun a => (A a * B a) i j) ((A' * B x + A x * B') i j) x := by
  have h : ∀ k ∈ (Finset.univ : Finset n),
      HasDerivAt (fun a => A a i k * B a k j) (A' i k * B x k j + A x i k * B' k j) x :=
    fun k _ => (hA i k).mul (hB k j)
  have hs := HasDerivAt.fun_sum h
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact hs

/-- The rotation law at first order, from differentiability alone. In the singular basis of the
base point let `Y a` be the perturbed matrix, `Y 0 = diag s`, with derivative `firstOrder s At Bt` at `0`
(entrywise), and let `Q a` be orthogonal with `(Q a)ᵀ * Y a` symmetric for every `a` (the polar
property), `Q 0 = 1`, differentiable at `0` with derivative `Z` (entrywise). Then `Z = rotation`. -/
theorem polar_generator (s : n → ℝ) {At Bt Z : Matrix n n ℝ} (hA : At.IsSymm) (hB : Bt.IsSymm)
    (hs : ∀ i j, s i + s j ≠ 0) {Y Q : ℝ → Matrix n n ℝ}
    (hY0 : Y 0 = diagonal s)
    (hY : ∀ i j, HasDerivAt (fun a => Y a i j) (firstOrder s At Bt i j) 0)
    (hQ0 : Q 0 = 1) (hQ : ∀ i j, HasDerivAt (fun a => Q a i j) (Z i j) 0)
    (horth : ∀ a, (Q a)ᵀ * Q a = 1) (hsym : ∀ a, ((Q a)ᵀ * Y a).IsSymm) :
    Z = rotation s At Bt := by
  have hQt : ∀ i j, HasDerivAt (fun a => (Q a)ᵀ i j) (Zᵀ i j) 0 := fun i j => hQ j i
  -- skew, from orthogonality
  have hZ : Zᵀ = -Z := by
    ext i j
    have h1 := hasDerivAt_mul_entry hQt hQ i j
    have h2 : HasDerivAt (fun a => ((Q a)ᵀ * Q a) i j) 0 0 := by
      simp only [horth]; exact hasDerivAt_const _ _
    have e := h1.unique h2
    simp only [hQ0, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply] at e
    simp only [Matrix.neg_apply]; linarith
  -- symmetry of the derivative of `Qᵀ Y`
  have hS : (Zᵀ * diagonal s + firstOrder s At Bt).IsSymm := by
    ext i j
    have h1 := hasDerivAt_mul_entry hQt hY i j
    have h2 := hasDerivAt_mul_entry hQt hY j i
    have h3 : (fun a => ((Q a)ᵀ * Y a) i j) = fun a => ((Q a)ᵀ * Y a) j i := by
      funext a; exact (hsym a).apply j i
    rw [h3] at h1
    have e := h1.unique h2
    simp only [hQ0, hY0, Matrix.transpose_one, Matrix.one_mul] at e
    simp only [Matrix.transpose_apply]
    exact e.symm
  exact generator_unique s hA hB hs hZ hS

/-- Entrywise product rule, rectangular factors. -/
theorem hasDerivAt_mul_entry_rect {l m p : Type*} [Fintype m] {A : ℝ → Matrix l m ℝ}
    {B : ℝ → Matrix m p ℝ} {A' : Matrix l m ℝ} {B' : Matrix m p ℝ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun a => A a i j) (A' i j) x)
    (hB : ∀ i j, HasDerivAt (fun a => B a i j) (B' i j) x) (i : l) (j : p) :
    HasDerivAt (fun a => (A a * B a) i j) ((A' * B x + A x * B') i j) x := by
  have h : ∀ k ∈ (Finset.univ : Finset m),
      HasDerivAt (fun a => A a i k * B a k j) (A' i k * B x k j + A x i k * B' k j) x :=
    fun k _ => (hA i k).mul (hB k j)
  have hs := HasDerivAt.fun_sum h
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact hs

/-- The rotation law for a wide matrix of full row rank, from differentiability alone. In the base point's
singular basis the input is `[diag s, 0]`. Let `Y a = [Y1 a, Y2 a] = H a * [Q1 a, Q2 a]` with `H a`
symmetric, `H 0 = diag s`, and `[Q1 a, Q2 a]` with orthonormal rows, `Q1 0 = 1`, `Q2 0 = 0`; all
differentiable at `0` (entrywise), `Y1` with derivative `firstOrder s At Bt` and `Y2` with
derivative `K2`. Then the derivative of `Q1` is `rotation s At Bt` and the derivative of `Q2` is
`diag s⁻¹ * K2`: the complement block is free of the singular values. -/
theorem polar_generator_rect {k : Type*} [Fintype k] (s : n → ℝ) {At Bt : Matrix n n ℝ}
    (hA : At.IsSymm) (hB : Bt.IsSymm) (hs : ∀ i j, s i + s j ≠ 0) (hs0 : ∀ i, s i ≠ 0)
    {H Q1 Y1 : ℝ → Matrix n n ℝ} {Q2 Y2 : ℝ → Matrix n k ℝ} {H' Z1 : Matrix n n ℝ}
    {Z2 K2 : Matrix n k ℝ}
    (hH0 : H 0 = diagonal s) (hHsym : ∀ a, (H a).IsSymm)
    (hH : ∀ i j, HasDerivAt (fun a => H a i j) (H' i j) 0)
    (hQ10 : Q1 0 = 1) (hQ20 : Q2 0 = 0)
    (hQ1 : ∀ i j, HasDerivAt (fun a => Q1 a i j) (Z1 i j) 0)
    (hQ2 : ∀ i j, HasDerivAt (fun a => Q2 a i j) (Z2 i j) 0)
    (hY1 : ∀ i j, HasDerivAt (fun a => Y1 a i j) (firstOrder s At Bt i j) 0)
    (hY2 : ∀ i j, HasDerivAt (fun a => Y2 a i j) (K2 i j) 0)
    (h1 : ∀ a, H a * Q1 a = Y1 a) (h2 : ∀ a, H a * Q2 a = Y2 a)
    (horth : ∀ a, Q1 a * (Q1 a)ᵀ + Q2 a * (Q2 a)ᵀ = 1) :
    Z1 = rotation s At Bt ∧ Z2 = diagonal (fun i => (s i)⁻¹) * K2 := by
  -- `H'` is symmetric
  have hH's : H'ᵀ = H' := by
    ext i j
    have e : (fun a => H a j i) = fun a => H a i j := by
      funext a; exact (hHsym a).apply i j
    have d := hH j i
    rw [e] at d
    simpa [Matrix.transpose_apply] using d.unique (hH i j)
  -- `H' + diag s * Z1 = K1`
  have e1 : H' + diagonal s * Z1 = firstOrder s At Bt := by
    ext i j
    have d := hasDerivAt_mul_entry hH hQ1 i j
    simp only [h1] at d
    have := d.unique (hY1 i j)
    simpa [hQ10, hH0] using this
  -- `diag s * Z2 = K2`
  have e2 : diagonal s * Z2 = K2 := by
    ext i j
    have d := hasDerivAt_mul_entry_rect hH hQ2 i j
    simp only [h2] at d
    have := d.unique (hY2 i j)
    simpa [hQ20, hH0] using this
  -- `Z1` is skew
  have hZ : Z1ᵀ = -Z1 := by
    ext i j
    have hQ1t : ∀ i j, HasDerivAt (fun a => (Q1 a)ᵀ i j) (Z1ᵀ i j) 0 := fun i j => hQ1 j i
    have hQ2t : ∀ (i : k) (j : n), HasDerivAt (fun a => (Q2 a)ᵀ i j) (Z2ᵀ i j) 0 :=
      fun i j => hQ2 j i
    have dA := hasDerivAt_mul_entry (A := Q1) (B := fun a => (Q1 a)ᵀ) hQ1 hQ1t j i
    have dB := hasDerivAt_mul_entry_rect (A := Q2) (B := fun a => (Q2 a)ᵀ) hQ2 hQ2t j i
    have dS := dA.add dB
    have c : HasDerivAt (fun a => (Q1 a * (Q1 a)ᵀ) j i + (Q2 a * (Q2 a)ᵀ) j i) 0 0 := by
      have : (fun a => (Q1 a * (Q1 a)ᵀ) j i + (Q2 a * (Q2 a)ᵀ) j i) = fun _ => (1 : Matrix n n ℝ) j i := by
        funext a
        have := congrFun (congrFun (horth a) j) i
        simpa [Matrix.add_apply] using this
      rw [this]; exact hasDerivAt_const _ _
    have e := dS.unique c
    simp only [hQ10, hQ20, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.add_apply,
      Matrix.zero_apply, Matrix.transpose_apply, add_zero] at e
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linarith
  refine ⟨?_, ?_⟩
  · refine generator_unique s hA hB hs hZ ?_
    rw [← e1, hZ]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_neg, hZ, hH's, Matrix.diagonal_transpose]
    simp only [neg_neg, Matrix.neg_mul]
    abel
  · rw [← e2]
    exact (complement_cancel s hs0 Z2).symm


/-! ## The polar factor and its differentiability -/

theorem posDef_transpose_mul_self {Y : Matrix n n ℝ} (hY : IsUnit Y) : (Yᵀ * Y).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_self Y (Matrix.mulVec_injective_iff_isUnit.2 hY)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem sqrt_mul_sqrt {G : Matrix n n ℝ} (hG : G.PosDef) : CFC.sqrt G * CFC.sqrt G = G :=
  CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg

theorem sqrt_transpose {G : Matrix n n ℝ} : (CFC.sqrt G)ᵀ = CFC.sqrt G := by
  have h : (CFC.sqrt G).IsHermitian := (CFC.sqrt_nonneg G).isSelfAdjoint
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The polar factor of an invertible matrix is orthogonal. -/
theorem polarFactor_orth {Y : Matrix n n ℝ} (hY : IsUnit Y) :
    (polarFactor Y)ᵀ * polarFactor Y = 1 := by
  have hG := posDef_transpose_mul_self hY
  have hu : IsUnit (CFC.sqrt (Yᵀ * Y)).det := hG.isUnit_det_sqrt
  unfold polarFactor
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, sqrt_transpose]
  calc (CFC.sqrt (Yᵀ * Y))⁻¹ * Yᵀ * (Y * (CFC.sqrt (Yᵀ * Y))⁻¹)
      = (CFC.sqrt (Yᵀ * Y))⁻¹ * (Yᵀ * Y) * (CFC.sqrt (Yᵀ * Y))⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt (Yᵀ * Y))⁻¹ * (CFC.sqrt (Yᵀ * Y) * CFC.sqrt (Yᵀ * Y)) * (CFC.sqrt (Yᵀ * Y))⁻¹ := by
        rw [sqrt_mul_sqrt hG]
    _ = 1 := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hu]

/-- `Qᵀ Y` is the symmetric factor. -/
theorem polarFactor_symm {Y : Matrix n n ℝ} (hY : IsUnit Y) :
    ((polarFactor Y)ᵀ * Y).IsSymm := by
  have hG := posDef_transpose_mul_self hY
  have hu : IsUnit (CFC.sqrt (Yᵀ * Y)).det := hG.isUnit_det_sqrt
  have e : (polarFactor Y)ᵀ * Y = CFC.sqrt (Yᵀ * Y) := by
    unfold polarFactor
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, sqrt_transpose, Matrix.mul_assoc]
    nth_rewrite 2 [← sqrt_mul_sqrt hG]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [e]
  exact sqrt_transpose

/-- The polar factor of a path through invertible matrices that is differentiable at `0` is
differentiable at `0`. -/
theorem differentiableAt_polarFactor {Y : ℝ → Matrix n n ℝ} (hY : ∀ a, IsUnit (Y a))
    (hd : DifferentiableAt ℝ Y 0) :
    DifferentiableAt ℝ (fun a => polarFactor (Y a)) 0 := by
  have hG : DifferentiableAt ℝ (fun a => (Y a)ᵀ * Y a) 0 := by
    have ht : DifferentiableAt ℝ (fun a => (Y a)ᵀ) 0 :=
      ((LinearMap.toContinuousLinearMap
        (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap).differentiableAt).comp (0 : ℝ) hd
    exact ht.mul hd
  have hpd : ∀ a, ((Y a)ᵀ * Y a) ∈ {P : Matrix n n ℝ | P.PosDef} :=
    fun a => posDef_transpose_mul_self (hY a)
  have hs : DifferentiableWithinAt ℝ (CFC.sqrt : Matrix n n ℝ → Matrix n n ℝ)
      {P : Matrix n n ℝ | P.PosDef} ((Y 0)ᵀ * Y 0) :=
    ((Matrix.contDiffOn_sqrt (𝕜 := ℝ) (k := 1)).differentiableOn (by norm_num)) _ (hpd 0)
  have hS : DifferentiableAt ℝ (fun a => CFC.sqrt ((Y a)ᵀ * Y a)) 0 := by
    have := hs.comp (0 : ℝ) hG.differentiableWithinAt (s := Set.univ) (fun a _ => hpd a)
    exact differentiableWithinAt_univ.1 this
  have hu : IsUnit (CFC.sqrt ((Y 0)ᵀ * Y 0)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (hpd 0).isUnit_det_sqrt
  have hI : DifferentiableAt ℝ (fun a => (CFC.sqrt ((Y a)ᵀ * Y a))⁻¹) 0 := by
    have hr : DifferentiableAt ℝ (Ring.inverse : Matrix n n ℝ → Matrix n n ℝ)
        (CFC.sqrt ((Y 0)ᵀ * Y 0)) := by
      obtain ⟨u, hu'⟩ := hu
      rw [← hu']
      exact (hasFDerivAt_ringInverse u).differentiableAt
    have := hr.comp (0 : ℝ) hS
    simpa [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using this
  exact hd.mul hI

/-- A matrix path that is differentiable entry by entry is differentiable. -/
theorem differentiableAt_of_entries (f : ℝ → Matrix n n ℝ)
    (h : ∀ i j, DifferentiableAt ℝ (fun a => f a i j) 0) : DifferentiableAt ℝ f 0 := by
  have e : f = fun a => ∑ i, ∑ j, f a i j • Matrix.single i j (1 : ℝ) := by
    funext a
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single (f a)
  rw [e]
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (h i j).smul_const _

/-- Entries of a differentiable matrix path. -/
theorem hasDerivAt_entry_of_differentiableAt {f : ℝ → Matrix n n ℝ} (h : DifferentiableAt ℝ f 0)
    (i j : n) : HasDerivAt (fun a => f a i j) (deriv f 0 i j) 0 :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h.hasDerivAt

/-- **The rotation law for wide matrices of full row rank, with no hypothesis on the polar factor.**
`Y a` is `n × (n ⊕ k)` with full row rank for every `a`, equals `[diag s, 0]` at `a = 0` and is
differentiable there entry by entry with derivative `Y'`, whose square block is
`firstOrder s At Bt`. Then the square block of the polar factor has derivative `rotation s At Bt`
and the complement block has derivative `(1 / s i) * Y' i j`. -/
theorem polarWide_generator {k : Type*} [Fintype k] [DecidableEq k] (s : n → ℝ)
    (hs : ∀ i, 0 < s i) {At Bt : Matrix n n ℝ} (hA : At.IsSymm) (hB : Bt.IsSymm)
    {Y : ℝ → Matrix n (n ⊕ k) ℝ} {Y' : Matrix n (n ⊕ k) ℝ}
    (hinj : ∀ a, Function.Injective (Y a).vecMul)
    (hY0 : Y 0 = Matrix.fromCols (diagonal s) 0)
    (hY : ∀ i j, HasDerivAt (fun a => Y a i j) (Y' i j) 0)
    (hY1 : ∀ i j, Y' i (Sum.inl j) = firstOrder s At Bt i j) :
    (∀ i j, HasDerivAt (fun a => polarWide (Y a) i (Sum.inl j)) (rotation s At Bt i j) 0) ∧
    (∀ i j, HasDerivAt (fun a => polarWide (Y a) i (Sum.inr j))
      ((s i)⁻¹ * Y' i (Sum.inr j)) 0) := by
  have hpd : ∀ a, (Y a * (Y a)ᵀ) ∈ {P : Matrix n n ℝ | P.PosDef} := fun a => by
    have h := Matrix.PosDef.mul_conjTranspose_self (Y a) (hinj a)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hYt : ∀ i j, HasDerivAt (fun a => (Y a)ᵀ i j) (Y'ᵀ i j) 0 := fun i j => hY j i
  have hGd : DifferentiableAt ℝ (fun a => Y a * (Y a)ᵀ) 0 :=
    differentiableAt_of_entries _ fun i j =>
      (hasDerivAt_mul_entry_rect hY hYt i j).differentiableAt
  have hsq : DifferentiableWithinAt ℝ (CFC.sqrt : Matrix n n ℝ → Matrix n n ℝ)
      {P : Matrix n n ℝ | P.PosDef} (Y 0 * (Y 0)ᵀ) :=
    ((Matrix.contDiffOn_sqrt (𝕜 := ℝ) (k := 1)).differentiableOn (by norm_num)) _ (hpd 0)
  have hHd : DifferentiableAt ℝ (fun a => CFC.sqrt (Y a * (Y a)ᵀ)) 0 := by
    have := hsq.comp (0 : ℝ) hGd.differentiableWithinAt (s := Set.univ) (fun a _ => hpd a)
    exact differentiableWithinAt_univ.1 this
  have hudet : ∀ a, IsUnit (CFC.sqrt (Y a * (Y a)ᵀ)).det := fun a => (hpd a).isUnit_det_sqrt
  have hId : DifferentiableAt ℝ (fun a => (CFC.sqrt (Y a * (Y a)ᵀ))⁻¹) 0 := by
    have hr : DifferentiableAt ℝ (Ring.inverse : Matrix n n ℝ → Matrix n n ℝ)
        (CFC.sqrt (Y 0 * (Y 0)ᵀ)) := by
      obtain ⟨u, hu'⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (hudet 0)
      rw [← hu']
      exact (hasFDerivAt_ringInverse u).differentiableAt
    have := hr.comp (0 : ℝ) hHd
    simpa [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using this
  set H : ℝ → Matrix n n ℝ := fun a => CFC.sqrt (Y a * (Y a)ᵀ) with hHdef
  set Hi : ℝ → Matrix n n ℝ := fun a => (CFC.sqrt (Y a * (Y a)ᵀ))⁻¹ with hHidef
  have hHe := hasDerivAt_entry_of_differentiableAt hHd
  have hHie := hasDerivAt_entry_of_differentiableAt hId
  have hQe : ∀ (i : n) (j : n ⊕ k), HasDerivAt (fun a => (Hi a * Y a) i j)
      ((deriv Hi 0 * Y 0 + Hi 0 * Y') i j) 0 := fun i j => hasDerivAt_mul_entry_rect hHie hY i j
  have hss : ∀ i j, s i + s j ≠ 0 := fun i j => (add_pos (hs i) (hs j)).ne'
  have hs0 : ∀ i, s i ≠ 0 := fun i => (hs i).ne'
  have hG0 : Y 0 * (Y 0)ᵀ = diagonal fun i => s i * s i := by
    rw [hY0, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, Matrix.transpose_zero, Matrix.mul_zero, add_zero]
  have hH0 : H 0 = diagonal s := by
    simp only [hHdef, hG0]
    rw [Matrix.sqrt_diagonal (fun i => mul_self_nonneg (s i))]
    congr 1
    funext i
    exact Real.sqrt_mul_self (hs i).le
  have hHsym : ∀ a, (H a).IsSymm := fun a => sqrt_transpose
  have hHiH : ∀ a, H a * Hi a = 1 := fun a => Matrix.mul_nonsing_inv _ (hudet a)
  have hHisym : ∀ a, (Hi a)ᵀ = Hi a := fun a => by
    simp only [hHidef]
    rw [Matrix.transpose_nonsing_inv, sqrt_transpose]
  have hQ0 : Hi 0 * Y 0 = Matrix.fromCols 1 0 := by
    have hi : Hi 0 = (diagonal s)⁻¹ := by
      have := hH0
      simp only [hHdef] at this
      simp only [hHidef, this]
    have hud : IsUnit (diagonal s : Matrix n n ℝ).det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hs0 i)
    rw [hi, hY0, Matrix.mul_fromCols, Matrix.nonsing_inv_mul _ hud, Matrix.mul_zero]
  have key := polar_generator_rect (k := k) s hA hB hss hs0 (H := H)
    (Q1 := fun a => (Hi a * Y a).submatrix id Sum.inl)
    (Y1 := fun a => (Y a).submatrix id Sum.inl)
    (Q2 := fun a => (Hi a * Y a).submatrix id Sum.inr)
    (Y2 := fun a => (Y a).submatrix id Sum.inr)
    (H' := deriv H 0)
    (Z1 := (deriv Hi 0 * Y 0 + Hi 0 * Y').submatrix id Sum.inl)
    (Z2 := (deriv Hi 0 * Y 0 + Hi 0 * Y').submatrix id Sum.inr)
    (K2 := Y'.submatrix id Sum.inr)
    hH0 hHsym hHe
    (by rw [hQ0]; ext i j; simp [Matrix.fromCols])
    (by rw [hQ0]; ext i j; simp [Matrix.fromCols])
    (fun i j => hQe i (Sum.inl j))
    (fun i j => hQe i (Sum.inr j))
    (fun i j => by simpa [hY1] using hY i (Sum.inl j))
    (fun i j => hY i (Sum.inr j))
    (fun a => by
      ext i j
      have := congrFun (congrFun (show H a * (Hi a * Y a) = Y a by
        rw [← Matrix.mul_assoc, hHiH a, Matrix.one_mul]) i) (Sum.inl j)
      simpa [Matrix.mul_apply] using this)
    (fun a => by
      ext i j
      have := congrFun (congrFun (show H a * (Hi a * Y a) = Y a by
        rw [← Matrix.mul_assoc, hHiH a, Matrix.one_mul]) i) (Sum.inr j)
      simpa [Matrix.mul_apply] using this)
    (fun a => by
      have hfull : (Hi a * Y a) * (Hi a * Y a)ᵀ = 1 := by
        rw [Matrix.transpose_mul, hHisym a]
        calc Hi a * Y a * ((Y a)ᵀ * Hi a) = Hi a * (Y a * (Y a)ᵀ) * Hi a := by
              simp only [Matrix.mul_assoc]
          _ = Hi a * (H a * H a) * Hi a := by
              rw [show H a * H a = Y a * (Y a)ᵀ from sqrt_mul_sqrt (hpd a)]
          _ = 1 := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hudet a), Matrix.one_mul, hHiH a]
      ext i j
      have := congrFun (congrFun hfull i) j
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using this)
  obtain ⟨e1, e2⟩ := key
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := hQe i (Sum.inl j)
    have e := congrFun (congrFun e1 i) j
    simp only [Matrix.submatrix_apply, id] at e
    rw [e] at h
    exact h
  · have h := hQe i (Sum.inr j)
    have e := congrFun (congrFun e2 i) j
    simp only [Matrix.submatrix_apply, id, Matrix.diagonal_mul] at e
    rw [e] at h
    exact h

/-- Entries of `exp (a • M)` have derivative `M i j` at `a = 0`. -/
theorem hasDerivAt_exp_entry {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ) (i j : m) :
    HasDerivAt (fun a : ℝ => exp (a • M) i j) (M i j) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) M (0 : ℝ)
  rw [zero_smul, exp_zero, one_mul] at h
  exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h

/-! ## Orthogonal changes of basis -/

/-- The positive square root commutes with an orthogonal change of basis. -/
theorem sqrt_conj {V G : Matrix n n ℝ} (hV : Vᵀ * V = 1) (hG : G.PosSemidef) :
    CFC.sqrt (V * G * Vᵀ) = V * CFC.sqrt G * Vᵀ := by
  apply CFC.sqrt_unique
  · calc V * CFC.sqrt G * Vᵀ * (V * CFC.sqrt G * Vᵀ)
        = V * CFC.sqrt G * (Vᵀ * V) * CFC.sqrt G * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (CFC.sqrt G * CFC.sqrt G) * Vᵀ := by
          rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = V * G * Vᵀ := by rw [CFC.sqrt_mul_sqrt_self G hG.nonneg]
  · have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G)).mul_mul_conjTranspose_same V
    rw [Matrix.nonneg_iff_posSemidef]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The polar factor commutes with orthogonal changes of basis on both sides. -/
theorem polarFactor_conj {U V Z : Matrix n n ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hZ : IsUnit Z) : polarFactor (U * Z * Vᵀ) = U * polarFactor Z * Vᵀ := by
  have hG := posDef_transpose_mul_self hZ
  have hu : IsUnit (CFC.sqrt (Zᵀ * Z)).det := hG.isUnit_det_sqrt
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have e : (U * Z * Vᵀ)ᵀ * (U * Z * Vᵀ) = V * (Zᵀ * Z) * Vᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc V * (Zᵀ * Uᵀ) * (U * Z * Vᵀ) = V * Zᵀ * (Uᵀ * U) * Z * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Zᵀ * Z) * Vᵀ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hinv : (V * CFC.sqrt (Zᵀ * Z) * Vᵀ)⁻¹ = V * (CFC.sqrt (Zᵀ * Z))⁻¹ * Vᵀ := by
    apply Matrix.inv_eq_right_inv
    calc V * CFC.sqrt (Zᵀ * Z) * Vᵀ * (V * (CFC.sqrt (Zᵀ * Z))⁻¹ * Vᵀ)
        = V * CFC.sqrt (Zᵀ * Z) * (Vᵀ * V) * (CFC.sqrt (Zᵀ * Z))⁻¹ * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (CFC.sqrt (Zᵀ * Z) * (CFC.sqrt (Zᵀ * Z))⁻¹) * Vᵀ := by
          rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, hV']
  unfold polarFactor
  rw [e, sqrt_conj hV hG.posSemidef, hinv]
  calc U * Z * Vᵀ * (V * (CFC.sqrt (Zᵀ * Z))⁻¹ * Vᵀ)
      = U * Z * (Vᵀ * V) * (CFC.sqrt (Zᵀ * Z))⁻¹ * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (Z * (CFC.sqrt (Zᵀ * Z))⁻¹) * Vᵀ := by
        rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- The wide polar factor commutes with orthogonal changes of basis on both sides. -/
theorem polarWide_conj {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix n n ℝ}
    {V : Matrix m m ℝ} {Z : Matrix n m ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hZ : Function.Injective Z.vecMul) : polarWide (U * Z * Vᵀ) = U * polarWide Z * Vᵀ := by
  have hG : (Z * Zᵀ).PosDef := by
    have h := Matrix.PosDef.mul_conjTranspose_self Z hZ
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hu : IsUnit (CFC.sqrt (Z * Zᵀ)).det := hG.isUnit_det_sqrt
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have e : (U * Z * Vᵀ) * (U * Z * Vᵀ)ᵀ = U * (Z * Zᵀ) * Uᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc U * Z * Vᵀ * (V * (Zᵀ * Uᵀ)) = U * Z * (Vᵀ * V) * Zᵀ * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Z * Zᵀ) * Uᵀ := by rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hinv : (U * CFC.sqrt (Z * Zᵀ) * Uᵀ)⁻¹ = U * (CFC.sqrt (Z * Zᵀ))⁻¹ * Uᵀ := by
    apply Matrix.inv_eq_right_inv
    calc U * CFC.sqrt (Z * Zᵀ) * Uᵀ * (U * (CFC.sqrt (Z * Zᵀ))⁻¹ * Uᵀ)
        = U * CFC.sqrt (Z * Zᵀ) * (Uᵀ * U) * (CFC.sqrt (Z * Zᵀ))⁻¹ * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (CFC.sqrt (Z * Zᵀ) * (CFC.sqrt (Z * Zᵀ))⁻¹) * Uᵀ := by
          rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, hU']
  unfold polarWide
  rw [e, sqrt_conj hU hG.posSemidef, hinv]
  calc U * (CFC.sqrt (Z * Zᵀ))⁻¹ * Uᵀ * (U * Z * Vᵀ)
      = U * (CFC.sqrt (Z * Zᵀ))⁻¹ * (Uᵀ * U) * Z * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = U * ((CFC.sqrt (Z * Zᵀ))⁻¹ * Z) * Vᵀ := by
        rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-! ## The polar factor is the orthogonal factor of the polar decomposition -/

theorem polarFactor_orthogonal {Y : Matrix n n ℝ} (hY : IsUnit Y) :
    (polarFactor Y)ᵀ * polarFactor Y = 1 :=
  polarFactor_orth hY

/-- `Qᵀ Y` is the positive square root of `Yᵀ Y`. -/
theorem polarFactor_transpose_mul {Y : Matrix n n ℝ} (hY : IsUnit Y) :
    (polarFactor Y)ᵀ * Y = CFC.sqrt (Yᵀ * Y) := by
  have hG := posDef_transpose_mul_self hY
  have hu : IsUnit (CFC.sqrt (Yᵀ * Y)).det := hG.isUnit_det_sqrt
  unfold polarFactor
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, sqrt_transpose, Matrix.mul_assoc]
  nth_rewrite 2 [← sqrt_mul_sqrt hG]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

theorem polarFactor_posDef {Y : Matrix n n ℝ} (hY : IsUnit Y) :
    ((polarFactor Y)ᵀ * Y).PosDef := by
  rw [polarFactor_transpose_mul hY]
  have hG := posDef_transpose_mul_self hY
  exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).posDef_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 hG.isUnit_det_sqrt)

theorem polarFactor_unique {Y Q : Matrix n n ℝ} (hY : IsUnit Y) (hQ : Qᵀ * Q = 1)
    (hH : (Qᵀ * Y).PosSemidef) : Q = polarFactor Y := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  have hsym : (Qᵀ * Y)ᵀ = Qᵀ * Y := by
    have h := hH.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hsq : Qᵀ * Y * (Qᵀ * Y) = Yᵀ * Y := by
    nth_rewrite 1 [← hsym]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Yᵀ * Q * (Qᵀ * Y) = Yᵀ * (Q * Qᵀ) * Y := by simp only [Matrix.mul_assoc]
      _ = Yᵀ * Y := by rw [hQ', Matrix.mul_one]
  have hs : CFC.sqrt (Yᵀ * Y) = Qᵀ * Y :=
    CFC.sqrt_unique hsq (Matrix.nonneg_iff_posSemidef.2 hH)
  have hYQ : Q * (Qᵀ * Y) = Y := by rw [← Matrix.mul_assoc, hQ', Matrix.one_mul]
  have hG := posDef_transpose_mul_self hY
  have hu : IsUnit (Qᵀ * Y).det := by rw [← hs]; exact hG.isUnit_det_sqrt
  unfold polarFactor
  rw [hs]
  calc Q = Q * ((Qᵀ * Y) * (Qᵀ * Y)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = Q * (Qᵀ * Y) * (Qᵀ * Y)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Y * (Qᵀ * Y)⁻¹ := by rw [hYQ]

theorem posDef_mul_transpose_self {m : Type*} [Fintype m] {Y : Matrix n m ℝ}
    (hY : Function.Injective Y.vecMul) : (Y * Yᵀ).PosDef := by
  have h := Matrix.PosDef.mul_conjTranspose_self Y hY
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem polarWide_orthonormal {m : Type*} [Fintype m] [DecidableEq m] {Y : Matrix n m ℝ}
    (hY : Function.Injective Y.vecMul) : polarWide Y * (polarWide Y)ᵀ = 1 := by
  have hG := posDef_mul_transpose_self hY
  have hu : IsUnit (CFC.sqrt (Y * Yᵀ)).det := hG.isUnit_det_sqrt
  unfold polarWide
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, sqrt_transpose]
  calc (CFC.sqrt (Y * Yᵀ))⁻¹ * Y * (Yᵀ * (CFC.sqrt (Y * Yᵀ))⁻¹)
      = (CFC.sqrt (Y * Yᵀ))⁻¹ * (Y * Yᵀ) * (CFC.sqrt (Y * Yᵀ))⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt (Y * Yᵀ))⁻¹ * (CFC.sqrt (Y * Yᵀ) * CFC.sqrt (Y * Yᵀ))
          * (CFC.sqrt (Y * Yᵀ))⁻¹ := by rw [sqrt_mul_sqrt hG]
    _ = 1 := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hu]

/-- The polar factor of a positive diagonal matrix is the identity. -/
theorem polarFactor_diagonal (s : n → ℝ) (hs : ∀ i, 0 < s i) :
    polarFactor (diagonal s : Matrix n n ℝ) = 1 := by
  have hX : IsUnit (diagonal s : Matrix n n ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (hs i).ne')
  have h2 : (diagonal s : Matrix n n ℝ)ᵀ * diagonal s = diagonal fun i => s i * s i := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  have h3 : CFC.sqrt (diagonal fun i => s i * s i : Matrix n n ℝ) = diagonal s := by
    rw [Matrix.sqrt_diagonal (fun i => mul_self_nonneg (s i))]
    congr 1
    funext i
    exact Real.sqrt_mul_self (hs i).le
  simp only [polarFactor, h2, h3]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hX)

theorem isUnit_diagonal (s : n → ℝ) (hs : ∀ i, 0 < s i) : IsUnit (diagonal s : Matrix n n ℝ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (hs i).ne')

/-! ## The derivative of the polar factor -/

/-- A skew `Z` with `Zᵀ diag(s) + K` symmetric is `skewPart s K`. -/
theorem skew_solve (s : n → ℝ) (hs : ∀ i j, s i + s j ≠ 0) {Z K : Matrix n n ℝ} (hZ : Zᵀ = -Z)
    (hS : (Zᵀ * diagonal s + K).IsSymm) : Z = skewPart s K := by
  ext i j
  have hji : Z j i = -Z i j := by
    have h := congrFun (congrFun hZ i) j
    simpa using h
  have h := hS.apply i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.transpose_apply] at h
  rw [hji] at h
  simp only [skewPart, Matrix.of_apply]
  rw [eq_div_iff (hs i j)]
  linear_combination h

/-- Continuity and invertibility at `0` give invertibility near `0`. -/
theorem eventually_isUnit {Y : ℝ → Matrix n n ℝ} (hY : ContinuousAt Y 0)
    (h0 : IsUnit (Y 0)) : ∀ᶠ a in 𝓝 (0 : ℝ), IsUnit (Y a) :=
  hY.eventually (Units.isOpen.mem_nhds h0)

/-- The derivative in the singular basis, for a path of invertible matrices. -/
theorem hasDerivAt_polarFactor_diag (s : n → ℝ) (hs : ∀ i, 0 < s i) {K : Matrix n n ℝ}
    {Y : ℝ → Matrix n n ℝ} (hYu : ∀ a, IsUnit (Y a)) (hY0 : Y 0 = diagonal s)
    (hY : ∀ i j, HasDerivAt (fun a => Y a i j) (K i j) 0) (i j : n) :
    HasDerivAt (fun a => polarFactor (Y a) i j) (skewPart s K i j) 0 := by
  have hYd : DifferentiableAt ℝ Y 0 :=
    differentiableAt_of_entries Y fun i j => (hY i j).differentiableAt
  have hQd := differentiableAt_polarFactor hYu hYd
  set Q : ℝ → Matrix n n ℝ := fun a => polarFactor (Y a) with hQ
  have hQe : ∀ i j, HasDerivAt (fun a => Q a i j) (deriv Q 0 i j) 0 :=
    hasDerivAt_entry_of_differentiableAt hQd
  have hQ0 : Q 0 = 1 := by simp only [hQ, hY0]; exact polarFactor_diagonal s hs
  have hQt : ∀ i j, HasDerivAt (fun a => (Q a)ᵀ i j) ((deriv Q 0)ᵀ i j) 0 := fun i j => hQe j i
  have hZ : (deriv Q 0)ᵀ = -deriv Q 0 := by
    ext i j
    have h1 := hasDerivAt_mul_entry hQt hQe i j
    have h2 : HasDerivAt (fun a => ((Q a)ᵀ * Q a) i j) 0 0 := by
      have e : (fun a => ((Q a)ᵀ * Q a) i j) = fun _ => (1 : Matrix n n ℝ) i j := by
        funext a; rw [polarFactor_orth (hYu a)]
      rw [e]; exact hasDerivAt_const _ _
    have e := h1.unique h2
    simp only [hQ0, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply] at e
    simp only [Matrix.neg_apply]; linarith
  have hS : ((deriv Q 0)ᵀ * diagonal s + K).IsSymm := by
    ext i j
    have h1 := hasDerivAt_mul_entry hQt hY i j
    have h2 := hasDerivAt_mul_entry hQt hY j i
    have h3 : (fun a => ((Q a)ᵀ * Y a) i j) = fun a => ((Q a)ᵀ * Y a) j i := by
      funext a; exact (polarFactor_symm (hYu a)).apply j i
    rw [h3] at h1
    have e := h1.unique h2
    simp only [hQ0, hY0, Matrix.transpose_one, Matrix.one_mul] at e
    simp only [Matrix.transpose_apply]
    exact e.symm
  have hss : ∀ i j, s i + s j ≠ 0 := fun i j => (add_pos (hs i) (hs j)).ne'
  rw [← skew_solve s hss hZ hS]
  exact hQe i j

/-- Entries of `U * P a * Vᵀ` for constant `U`, `V`. -/
theorem hasDerivAt_conj_entry {l m p q : Type*} [Fintype m] [Fintype p] (U : Matrix l m ℝ)
    (W : Matrix p q ℝ) {P : ℝ → Matrix m p ℝ} {P' : Matrix m p ℝ}
    (hP : ∀ i j, HasDerivAt (fun a => P a i j) (P' i j) 0) (i : l) (j : q) :
    HasDerivAt (fun a => (U * P a * W) i j) ((U * P' * W) i j) 0 := by
  have hU0 : ∀ i j, HasDerivAt (fun _ : ℝ => U i j) ((0 : Matrix l m ℝ) i j) 0 :=
    fun i j => by simpa using hasDerivAt_const (0 : ℝ) (U i j)
  have hW0 : ∀ i j, HasDerivAt (fun _ : ℝ => W i j) ((0 : Matrix p q ℝ) i j) 0 :=
    fun i j => by simpa using hasDerivAt_const (0 : ℝ) (W i j)
  have hUP := hasDerivAt_mul_entry_rect hU0 hP
  have h := hasDerivAt_mul_entry_rect hUP hW0 i j
  simpa using h

theorem isUnit_of_orth {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) : IsUnit U :=
  IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 hU)

theorem hasDerivAt_polarFactor (s : n → ℝ) (hs : ∀ i, 0 < s i) {U V K : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {Y : ℝ → Matrix n n ℝ}
    (hY0 : Y 0 = U * diagonal s * Vᵀ)
    (hY : ∀ i j, HasDerivAt (fun a => Y a i j) (K i j) 0) (i j : n) :
    HasDerivAt (fun a => polarFactor (Y a) i j) ((U * skewPart s (Uᵀ * K * V) * Vᵀ) i j) 0 := by
  classical
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have hUt : IsUnit Uᵀ := IsUnit.of_mul_eq_one _ hU
  have hVu : IsUnit V := isUnit_of_orth hV
  have h0 : IsUnit (Y 0) := by
    rw [hY0]
    exact ((isUnit_of_orth hU).mul (isUnit_diagonal s hs)).mul (IsUnit.of_mul_eq_one _ hV)
  have hev := eventually_isUnit
    (differentiableAt_of_entries Y fun i j => (hY i j).differentiableAt).continuousAt h0
  -- the path, made invertible everywhere without changing it near `0`
  set Y1 : ℝ → Matrix n n ℝ := fun a => if IsUnit (Y a) then Y a else Y 0 with hY1
  have hY1u : ∀ a, IsUnit (Y1 a) := by
    intro a
    by_cases h : IsUnit (Y a)
    · simp only [hY1, h, ite_true]
    · simp only [hY1, h, ite_false]; exact h0
  have hY1eq : ∀ᶠ a in 𝓝 (0 : ℝ), Y1 a = Y a := by
    filter_upwards [hev] with a ha
    simp only [hY1, ha, ite_true]
  have hY1d : ∀ i j, HasDerivAt (fun a => Y1 a i j) (K i j) 0 := fun i j =>
    (hY i j).congr_of_eventuallyEq (hY1eq.mono fun a ha => by simp only [ha])
  have hY10 : Y1 0 = U * diagonal s * Vᵀ := by simp only [hY1, h0, ite_true]; exact hY0
  -- in the singular basis
  set Z : ℝ → Matrix n n ℝ := fun a => Uᵀ * Y1 a * V with hZ
  have hZu : ∀ a, IsUnit (Z a) := fun a => (hUt.mul (hY1u a)).mul hVu
  have hZ0 : Z 0 = diagonal s := by
    simp only [hZ, hY10]
    calc Uᵀ * (U * diagonal s * Vᵀ) * V = (Uᵀ * U) * diagonal s * (Vᵀ * V) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal s := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  have hZd : ∀ i j, HasDerivAt (fun a => Z a i j) ((Uᵀ * K * V) i j) 0 :=
    hasDerivAt_conj_entry Uᵀ V hY1d
  have hP := hasDerivAt_polarFactor_diag s hs hZu hZ0 hZd
  have hfin := hasDerivAt_conj_entry U Vᵀ hP i j
  refine hfin.congr_of_eventuallyEq ?_
  filter_upwards [hY1eq] with a ha
  have e : Y a = U * Z a * Vᵀ := by
    simp only [hZ, ha]
    calc Y a = (U * Uᵀ) * Y a * (V * Vᵀ) := by rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * Y a * V) * Vᵀ := by simp only [Matrix.mul_assoc]
  rw [e, polarFactor_conj hU hV (hZu a)]

/-! ## Two-sided perturbation -/

theorem abs_rotation_le (s : n → ℝ) (hs : ∀ i, 0 < s i) (A B : Matrix n n ℝ) (i j : n) :
    |rotation s A B i j| ≤ |A i j - B i j| := by
  have hpos : 0 < s i + s j := add_pos (hs i) (hs j)
  have hgap : |s i - s j| ≤ s i + s j := abs_le.2 ⟨by linarith [hs i, hs j], by linarith [hs i, hs j]⟩
  simp only [rotation, Matrix.of_apply]
  rw [abs_div, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left hgap (abs_nonneg _)


/-- `skewPart` of the first-order change of a two-sided perturbation is the rotation rate. -/
theorem skewPart_firstOrder (s : n → ℝ) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    skewPart s (firstOrder s A B) = rotation s A B := by
  ext i j
  have ha : A j i = A i j := hA.apply i j
  have hb : B j i = B i j := hB.apply i j
  simp only [skewPart, rotation, firstOrder, Matrix.of_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]
  ring

theorem isSymm_conj {m : Type*} [Fintype m] {U A : Matrix m m ℝ} (hA : A.IsSymm) :
    (Uᵀ * A * U).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
    Matrix.mul_assoc]

/-- Entrywise derivative of a two-sided perturbation `F a * X * G a` at `a = 0`. -/
theorem hasDerivAt_twoSided {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {A : Matrix m m ℝ} {B : Matrix p p ℝ} (X : Matrix m p ℝ)
    {F : ℝ → Matrix m m ℝ} {G : ℝ → Matrix p p ℝ} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : ∀ i j, HasDerivAt (fun a => F a i j) (-A i j) 0)
    (hG : ∀ i j, HasDerivAt (fun a => G a i j) (-B i j) 0) (i : m) (j : p) :
    HasDerivAt (fun a => (F a * X * G a) i j) ((-(A * X + X * B)) i j) 0 := by
  have hF' : ∀ i j, HasDerivAt (fun a => F a i j) ((-A) i j) 0 := fun i j => by
    simpa using hF i j
  have hG' : ∀ i j, HasDerivAt (fun a => G a i j) ((-B) i j) 0 := fun i j => by
    simpa using hG i j
  have hX : ∀ i j, HasDerivAt (fun _ : ℝ => X i j) ((0 : Matrix m p ℝ) i j) 0 :=
    fun i j => by simpa using hasDerivAt_const (0 : ℝ) (X i j)
  have h1 := hasDerivAt_mul_entry_rect hF' hX
  have h2 := hasDerivAt_mul_entry_rect h1 hG' i j
  have e : ((-A * X + F 0 * (0 : Matrix m p ℝ)) * G 0 + F 0 * X * -B : Matrix m p ℝ)
      = -(A * X + X * B) := by
    rw [hF0, hG0]
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul,
      Matrix.mul_neg, neg_add]
  rw [e] at h2
  exact h2

theorem polarFactor_rotation (s : n → ℝ) (hs : ∀ i, 0 < s i) {U V A B : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hA : A.IsSymm) (hB : B.IsSymm)
    {F G : ℝ → Matrix n n ℝ} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : ∀ i j, HasDerivAt (fun a => F a i j) (-A i j) 0)
    (hG : ∀ i j, HasDerivAt (fun a => G a i j) (-B i j) 0) (i j : n) :
    HasDerivAt (fun a => polarFactor (F a * (U * diagonal s * Vᵀ) * G a) i j)
      ((U * rotation s (Uᵀ * A * U) (Vᵀ * B * V) * Vᵀ) i j) 0 := by
  have hY0 : F 0 * (U * diagonal s * Vᵀ) * G 0 = U * diagonal s * Vᵀ := by
    rw [hF0, hG0, Matrix.one_mul, Matrix.mul_one]
  have h := hasDerivAt_polarFactor s hs hU hV
    (Y := fun a => F a * (U * diagonal s * Vᵀ) * G a) hY0
    (hasDerivAt_twoSided (U * diagonal s * Vᵀ) hF0 hG0 hF hG) i j
  have e : Uᵀ * -(A * (U * diagonal s * Vᵀ) + U * diagonal s * Vᵀ * B) * V
      = firstOrder s (Uᵀ * A * U) (Vᵀ * B * V) := by
    unfold firstOrder
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
    congr 2
    · calc Uᵀ * (A * (U * diagonal s * Vᵀ)) * V = Uᵀ * A * U * diagonal s * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Uᵀ * A * U * diagonal s := by rw [hV, Matrix.mul_one]
    · calc Uᵀ * (U * diagonal s * Vᵀ * B) * V = (Uᵀ * U) * diagonal s * (Vᵀ * B * V) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal s * (Vᵀ * B * V) := by rw [hU, Matrix.one_mul]
  rw [e, skewPart_firstOrder s (isSymm_conj hA) (isSymm_conj hB)] at h
  exact h

theorem polarFactor_rotation_exp (s : n → ℝ) (hs : ∀ i, 0 < s i) {U V A B : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hA : A.IsSymm) (hB : B.IsSymm) (i j : n) :
    HasDerivAt
      (fun a : ℝ => polarFactor (exp (a • (-A)) * (U * diagonal s * Vᵀ) * exp (a • (-B))) i j)
      ((U * rotation s (Uᵀ * A * U) (Vᵀ * B * V) * Vᵀ) i j) 0 :=
  polarFactor_rotation s hs hU hV hA hB (F := fun a : ℝ => exp (a • (-A)))
    (G := fun a : ℝ => exp (a • (-B))) (by simp) (by simp)
    (fun i j => by simpa using hasDerivAt_exp_entry (-A) i j)
    (fun i j => by simpa using hasDerivAt_exp_entry (-B) i j) i j

theorem polarFactor_rotation_eq_zero_of_orthogonal {W A B : Matrix n n ℝ} {c : ℝ} (hc : 0 < c)
    (hW : Wᵀ * W = 1) (hA : A.IsSymm) (hB : B.IsSymm)
    {F G : ℝ → Matrix n n ℝ} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : ∀ i j, HasDerivAt (fun a => F a i j) (-A i j) 0)
    (hG : ∀ i j, HasDerivAt (fun a => G a i j) (-B i j) 0) (i j : n) :
    HasDerivAt (fun a => polarFactor (F a * (c • W) * G a) i j) 0 0 := by
  have h1 : ((1 : Matrix n n ℝ))ᵀ * 1 = 1 := by simp
  have h := polarFactor_rotation (fun _ : n => c) (fun _ => hc) hW h1 hA hB hF0 hG0 hF hG i j
  have eX : W * diagonal (fun _ : n => c) * (1 : Matrix n n ℝ)ᵀ = c • W := by
    ext i j
    simp [Matrix.mul_diagonal, mul_comm]
  have eR : rotation (fun _ : n => c) (Wᵀ * A * W) ((1 : Matrix n n ℝ)ᵀ * B * 1) = 0 := by
    ext i j
    simp [rotation]
  rw [eX, eR] at h
  simpa using h

/-- A singular value decomposition of an invertible real matrix. -/
theorem exists_svd {X : Matrix n n ℝ} (hX : IsUnit X) :
    ∃ (U V : Matrix n n ℝ) (s : n → ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < s i) ∧
      X = U * diagonal s * Vᵀ := by
  have hG := posDef_transpose_mul_self hX
  set V : Matrix n n ℝ := (hG.1.eigenvectorUnitary : Matrix n n ℝ) with hVdef
  set lam : n → ℝ := hG.1.eigenvalues with hlam
  have hVV : Vᵀ * V = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').1 hG.1.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hVV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hVV
  have hspec : Xᵀ * X = V * diagonal lam * Vᵀ := by
    have h := hG.1.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have hpos : ∀ i, 0 < lam i := fun i => hG.eigenvalues_pos i
  set s : n → ℝ := fun i => Real.sqrt (lam i) with hs
  have hspos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hpos i)
  set U : Matrix n n ℝ := X * V * diagonal (fun i => (s i)⁻¹) with hUdef
  refine ⟨U, V, s, ?_, hVV, hspos, ?_⟩
  · have hmid : Vᵀ * (Xᵀ * X) * V = diagonal lam := by
      rw [hspec]
      calc Vᵀ * (V * diagonal lam * Vᵀ) * V = (Vᵀ * V) * diagonal lam * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal lam := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
    calc Uᵀ * U = diagonal (fun i => (s i)⁻¹) * (Vᵀ * (Xᵀ * X) * V)
          * diagonal (fun i => (s i)⁻¹) := by
          simp only [hUdef, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = 1 := by
          rw [hmid, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
            ← Matrix.diagonal_one]
          congr 1
          funext i
          have h1 : s i * s i = lam i := Real.mul_self_sqrt (hpos i).le
          have h2 : s i ≠ 0 := (hspos i).ne'
          rw [← h1]
          field_simp
  · calc X = X * (V * Vᵀ) := by rw [hVV', Matrix.mul_one]
      _ = X * V * (diagonal (fun i => (s i)⁻¹) * diagonal s) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : ℝ) := by
            funext i; exact inv_mul_cancel₀ (hspos i).ne'
          rw [this, Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * diagonal s * Vᵀ := by simp only [hUdef, Matrix.mul_assoc]

theorem polarFactor_rotation_eq_zero_of_intertwined {X A B : Matrix n n ℝ} (hX : IsUnit X)
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A * polarFactor X = polarFactor X * B)
    {F G : ℝ → Matrix n n ℝ} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : ∀ i j, HasDerivAt (fun a => F a i j) (-A i j) 0)
    (hG : ∀ i j, HasDerivAt (fun a => G a i j) (-B i j) 0) (i j : n) :
    HasDerivAt (fun a => polarFactor (F a * X * G a) i j) 0 0 := by
  obtain ⟨U, V, s, hU, hV, hs, rfl⟩ := exists_svd hX
  have hQ : polarFactor (U * diagonal s * Vᵀ) = U * Vᵀ := by
    rw [polarFactor_conj hU hV (isUnit_diagonal s hs), polarFactor_diagonal s hs, Matrix.mul_one]
  rw [hQ] at hAB
  have hEq : Uᵀ * A * U = Vᵀ * B * V := by
    calc Uᵀ * A * U = Uᵀ * (A * (U * Vᵀ)) * V := by
          simp only [Matrix.mul_assoc]; rw [hV, Matrix.mul_one]
      _ = Uᵀ * (U * Vᵀ * B) * V := by rw [hAB]
      _ = (Uᵀ * U) * (Vᵀ * B * V) := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * B * V := by rw [hU, Matrix.one_mul]
  have h := polarFactor_rotation s hs hU hV hA hB hF0 hG0 hF hG i j
  rw [hEq, rotation_eq_zero_of_eq] at h
  simpa using h

/-! ## Wide matrices of full row rank -/

theorem injective_vecMul_of_isUnit {m : Type*} [Fintype m] {Y : Matrix n m ℝ}
    (h : IsUnit (Y * Yᵀ)) : Function.Injective Y.vecMul := by
  intro v w hvw
  have h2 : v ᵥ* (Y * Yᵀ) = w ᵥ* (Y * Yᵀ) := by
    have hvw' : v ᵥ* Y = w ᵥ* Y := hvw
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvw']
  exact Matrix.vecMul_injective_iff_isUnit.2 h h2

/-- The two blocks of the first-order change of `[diag s, 0]` under a two-sided perturbation. -/
theorem wide_blocks {k : Type*} [Fintype k] [DecidableEq k] (s : n → ℝ) (hs : ∀ i, 0 < s i)
    (At : Matrix n n ℝ) (Bt : Matrix (n ⊕ k) (n ⊕ k) ℝ) :
    (∀ i j, (-(At * Matrix.fromCols (diagonal s) (0 : Matrix n k ℝ)
        + Matrix.fromCols (diagonal s) (0 : Matrix n k ℝ) * Bt)) i (Sum.inl j)
        = firstOrder s At (Bt.submatrix Sum.inl Sum.inl) i j) ∧
    (∀ i j, (s i)⁻¹ * (-(At * Matrix.fromCols (diagonal s) (0 : Matrix n k ℝ)
        + Matrix.fromCols (diagonal s) (0 : Matrix n k ℝ) * Bt)) i (Sum.inr j)
        = -Bt (Sum.inl i) (Sum.inr j)) := by
  constructor
  · intro i j
    simp [firstOrder, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols,
      Matrix.diagonal_apply]
  · intro i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols, Matrix.diagonal_apply]
    field_simp [(hs i).ne']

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
  classical
  set X0 : Matrix n (n ⊕ k) ℝ := Matrix.fromCols (diagonal s) (0 : Matrix n k ℝ) with hX0
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have hX0inj : Function.Injective X0.vecMul := by
    intro v w hvw
    funext i
    have h := congrFun hvw (Sum.inl i)
    simp only [hX0, Matrix.vecMul_fromCols, Sum.elim_inl, Matrix.vecMul_diagonal] at h
    exact mul_right_cancel₀ (hs i).ne' h
  -- the path in the singular basis
  set Z : ℝ → Matrix n (n ⊕ k) ℝ := fun a => Uᵀ * (F a * (U * X0 * Vᵀ) * G a) * V with hZ
  have hZ0 : Z 0 = X0 := by
    simp only [hZ, hF0, hG0, Matrix.one_mul, Matrix.mul_one]
    calc Uᵀ * (U * X0 * Vᵀ) * V = (Uᵀ * U) * X0 * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = X0 := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  have eK : Uᵀ * -(A * (U * X0 * Vᵀ) + U * X0 * Vᵀ * B) * V
      = -(Uᵀ * A * U * X0 + X0 * (Vᵀ * B * V)) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
    congr 2
    · calc Uᵀ * (A * (U * X0 * Vᵀ)) * V = Uᵀ * A * U * X0 * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Uᵀ * A * U * X0 := by rw [hV, Matrix.mul_one]
    · calc Uᵀ * (U * X0 * Vᵀ * B) * V = (Uᵀ * U) * X0 * (Vᵀ * B * V) := by
            simp only [Matrix.mul_assoc]
        _ = X0 * (Vᵀ * B * V) := by rw [hU, Matrix.one_mul]
  have hZd : ∀ i j, HasDerivAt (fun a => Z a i j)
      ((-(Uᵀ * A * U * X0 + X0 * (Vᵀ * B * V))) i j) 0 := by
    intro i j
    have h := hasDerivAt_conj_entry Uᵀ V (hasDerivAt_twoSided (U * X0 * Vᵀ) hF0 hG0 hF hG) i j
    rw [eK] at h
    exact h
  -- full row rank near `0`
  have hZt : ∀ i j, HasDerivAt (fun a => (Z a)ᵀ i j)
      ((-(Uᵀ * A * U * X0 + X0 * (Vᵀ * B * V)))ᵀ i j) 0 := fun i j => hZd j i
  have hWc : ContinuousAt (fun a => Z a * (Z a)ᵀ) 0 :=
    (differentiableAt_of_entries _ fun i j =>
      (hasDerivAt_mul_entry_rect hZd hZt i j).differentiableAt).continuousAt
  have hW0 : IsUnit (Z 0 * (Z 0)ᵀ) := by
    rw [hZ0]; exact (posDef_mul_transpose_self hX0inj).isUnit
  have hev := eventually_isUnit hWc hW0
  set Z1 : ℝ → Matrix n (n ⊕ k) ℝ :=
    fun a => if Function.Injective (Z a).vecMul then Z a else X0 with hZ1
  have hZ1inj : ∀ a, Function.Injective (Z1 a).vecMul := by
    intro a
    by_cases h : Function.Injective (Z a).vecMul
    · simp only [hZ1, h, ite_true]
    · simp only [hZ1, h, ite_false]; exact hX0inj
  have hZ1eq : ∀ᶠ a in 𝓝 (0 : ℝ), Z1 a = Z a := by
    filter_upwards [hev] with a ha
    simp only [hZ1, injective_vecMul_of_isUnit ha, ite_true]
  have hZ1d : ∀ i j, HasDerivAt (fun a => Z1 a i j)
      ((-(Uᵀ * A * U * X0 + X0 * (Vᵀ * B * V))) i j) 0 := fun i j =>
    (hZd i j).congr_of_eventuallyEq (hZ1eq.mono fun a ha => by simp only [ha])
  have hZ10 : Z1 0 = X0 := by
    have h : Function.Injective (Z 0).vecMul := by rw [hZ0]; exact hX0inj
    simp only [hZ1, h, ite_true]; exact hZ0
  obtain ⟨b1, b2⟩ := wide_blocks (k := k) s hs (Uᵀ * A * U) (Vᵀ * B * V)
  have hB11 : ((Vᵀ * B * V).submatrix Sum.inl Sum.inl).IsSymm := by
    ext i j
    exact (isSymm_conj hB).apply (Sum.inl i) (Sum.inl j)
  obtain ⟨r1, r2⟩ := polarWide_generator (k := k) s hs (isSymm_conj hA) hB11
    (Y := Z1) hZ1inj hZ10 hZ1d b1
  have hP : ∀ i (c : n ⊕ k), HasDerivAt (fun a => polarWide (Z1 a) i c)
      (rotationWide s (Uᵀ * A * U) (Vᵀ * B * V) i c) 0 := by
    intro i c
    cases c with
    | inl j => simpa [rotationWide] using r1 i j
    | inr j =>
      have h := r2 i j
      rw [b2 i j] at h
      simpa [rotationWide] using h
  have hfin := hasDerivAt_conj_entry U Vᵀ hP i j
  refine hfin.congr_of_eventuallyEq ?_
  filter_upwards [hZ1eq] with a ha
  have e : F a * (U * X0 * Vᵀ) * G a = U * Z1 a * Vᵀ := by
    rw [ha]
    simp only [hZ]
    calc F a * (U * X0 * Vᵀ) * G a
        = (U * Uᵀ) * (F a * (U * X0 * Vᵀ) * G a) * (V * Vᵀ) := by
          rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * (F a * (U * X0 * Vᵀ) * G a) * V) * Vᵀ := by simp only [Matrix.mul_assoc]
  rw [e, polarWide_conj hU hV (hZ1inj a)]

end PolarRotation
