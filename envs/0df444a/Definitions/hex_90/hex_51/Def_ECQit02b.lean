-- Prove2me | Definitions.hex_90.hex_51.Def_ECQit02b
-- name    : ECQit02b
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:16:41.444427+00:00
-- url     : https://prove2.me/theorems/90513005-39c9-5911-be20-0891c80da775
-- title:
--   Spectra, support and positive matrix powers
-- statement:
--   The support relation between positive matrices can be expressed by inclusion of kernels. Isometric conjugation preserves the nonzero spectrum with multiplicities. The resulting trace identities describe positive matrix powers under tensor products and changes of basis.
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean

import Definitions.hex_f6.hex_31.Def_ECQit02

/-
Copyright (c) 2026 QuAIR.
Released under the Apache 2.0 license.
Authors: QuAIR Team
Adapted from QuAIR/Lean-QIT c1d59b133b56e3d79efb11ee46a728d290f761f5
with compatibility changes from 8a931d4bda61ba503cfc0728704cfef5dedf2cff.
Selected results grouped for Lean 4.33.1. The original theorem names are retained.
-/

/- QIT.States.Schatten -/
section
open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

omit [DecidableEq a] in
theorem partialTraceB_leftKroneckerOne_mul
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : CMatrix a) :
    partialTraceB (a := a) (b := b) (Matrix.kronecker U (1 : CMatrix b) * X) =
      U * partialTraceB (a := a) (b := b) X := by
  ext i i'
  simp [partialTraceB, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq a] in
theorem partialTraceB_mul_leftKroneckerOne
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : CMatrix a) :
    partialTraceB (a := a) (b := b) (X * Matrix.kronecker U (1 : CMatrix b)) =
      partialTraceB (a := a) (b := b) X * U := by
  ext i i'
  simp [partialTraceB, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem partialTraceB_left_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : Matrix.unitaryGroup a ℂ) :
    partialTraceB (a := a) (b := b)
        (star (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) * X *
          Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) =
      star (U : CMatrix a) * partialTraceB (a := a) (b := b) X *
        (U : CMatrix a) := by
  have hstar :
      star (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) =
        Matrix.kronecker (star (U : CMatrix a)) (1 : CMatrix b) := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.conjTranspose_kronecker (U : CMatrix a) (1 : CMatrix b)
  rw [hstar]
  calc
    partialTraceB (a := a) (b := b)
        ((Matrix.kronecker (star (U : CMatrix a)) (1 : CMatrix b) * X) *
          Matrix.kronecker (U : CMatrix a) (1 : CMatrix b))
        =
          partialTraceB (a := a) (b := b)
            (Matrix.kronecker (star (U : CMatrix a)) (1 : CMatrix b) * X) *
            (U : CMatrix a) := by
            rw [partialTraceB_mul_leftKroneckerOne]
    _ = (star (U : CMatrix a) * partialTraceB (a := a) (b := b) X) *
          (U : CMatrix a) := by
            rw [partialTraceB_leftKroneckerOne_mul]
    _ = star (U : CMatrix a) * partialTraceB (a := a) (b := b) X *
          (U : CMatrix a) := by
            rw [Matrix.mul_assoc]

theorem partialTraceB_right_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (V : Matrix.unitaryGroup b ℂ) :
    partialTraceB (a := a) (b := b)
        (star (Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) * X *
          Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) =
      partialTraceB (a := a) (b := b) X := by
  classical
  ext i i'
  have hstar :
      star (Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) =
        Matrix.kronecker (1 : CMatrix a) (star (V : CMatrix b)) := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.conjTranspose_kronecker (1 : CMatrix a) (V : CMatrix b)
  rw [hstar]
  simp [partialTraceB, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm, mul_comm]
  have hunit : (V : CMatrix b) * star (V : CMatrix b) = 1 :=
    Unitary.coe_mul_star_self V
  have hrow : ∀ x₁ x₂ : b,
      (∑ x, (V : CMatrix b) x₁ x * star ((V : CMatrix b) x₂ x)) =
        if x₁ = x₂ then 1 else 0 := by
    intro x₁ x₂
    have h := congrFun (congrFun hunit x₁) x₂
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h
  calc
    ∑ x, ∑ x_1, ∑ x_2,
        X (i, x_2) (i', x_1) *
          ((V : CMatrix b) x_1 x * star ((V : CMatrix b) x_2 x))
        =
      ∑ x_1, ∑ x_2, ∑ x,
        X (i, x_2) (i', x_1) *
          ((V : CMatrix b) x_1 x * star ((V : CMatrix b) x_2 x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_1 _ => ?_
        rw [Finset.sum_comm]
    _ =
      ∑ x_1, ∑ x_2,
        X (i, x_2) (i', x_1) *
          (∑ x, (V : CMatrix b) x_1 x * star ((V : CMatrix b) x_2 x)) := by
        simp [Finset.mul_sum]
    _ = ∑ x_1, ∑ x_2,
        X (i, x_2) (i', x_1) * (if x_1 = x_2 then 1 else 0) := by
        simp_rw [hrow]
    _ = ∑ j, X (i, j) (i', j) := by
        simp

theorem partialTraceA_rightKroneckerOne_mul
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (V : CMatrix b) :
    partialTraceA (a := a) (b := b) (Matrix.kronecker (1 : CMatrix a) V * X) =
      V * partialTraceA (a := a) (b := b) X := by
  ext j j'
  simp [partialTraceA, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem partialTraceA_mul_rightKroneckerOne
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (V : CMatrix b) :
    partialTraceA (a := a) (b := b) (X * Matrix.kronecker (1 : CMatrix a) V) =
      partialTraceA (a := a) (b := b) X * V := by
  ext j j'
  simp [partialTraceA, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem partialTraceA_right_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (V : Matrix.unitaryGroup b ℂ) :
    partialTraceA (a := a) (b := b)
        (star (Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) * X *
          Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) =
      star (V : CMatrix b) * partialTraceA (a := a) (b := b) X *
        (V : CMatrix b) := by
  have hstar :
      star (Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)) =
        Matrix.kronecker (1 : CMatrix a) (star (V : CMatrix b)) := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.conjTranspose_kronecker (1 : CMatrix a) (V : CMatrix b)
  rw [hstar]
  calc
    partialTraceA (a := a) (b := b)
        ((Matrix.kronecker (1 : CMatrix a) (star (V : CMatrix b)) * X) *
          Matrix.kronecker (1 : CMatrix a) (V : CMatrix b))
        =
          partialTraceA (a := a) (b := b)
            (Matrix.kronecker (1 : CMatrix a) (star (V : CMatrix b)) * X) *
            (V : CMatrix b) := by
            rw [partialTraceA_mul_rightKroneckerOne]
    _ = (star (V : CMatrix b) * partialTraceA (a := a) (b := b) X) *
          (V : CMatrix b) := by
            rw [partialTraceA_rightKroneckerOne_mul]
    _ = star (V : CMatrix b) * partialTraceA (a := a) (b := b) X *
          (V : CMatrix b) := by
            rw [Matrix.mul_assoc]

theorem partialTraceA_left_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : Matrix.unitaryGroup a ℂ) :
    partialTraceA (a := a) (b := b)
        (star (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) * X *
          Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) =
      partialTraceA (a := a) (b := b) X := by
  classical
  ext j j'
  have hstar :
      star (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)) =
        Matrix.kronecker (star (U : CMatrix a)) (1 : CMatrix b) := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.conjTranspose_kronecker (U : CMatrix a) (1 : CMatrix b)
  rw [hstar]
  simp [partialTraceA, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm, mul_comm]
  have hunit : (U : CMatrix a) * star (U : CMatrix a) = 1 :=
    Unitary.coe_mul_star_self U
  have hrow : ∀ x₁ x₂ : a,
      (∑ x, (U : CMatrix a) x₁ x * star ((U : CMatrix a) x₂ x)) =
        if x₁ = x₂ then 1 else 0 := by
    intro x₁ x₂
    have h := congrFun (congrFun hunit x₁) x₂
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h
  calc
    ∑ x, ∑ x_1, ∑ x_2,
        X (x_2, j) (x_1, j') *
          ((U : CMatrix a) x_1 x * star ((U : CMatrix a) x_2 x))
        =
      ∑ x_1, ∑ x_2, ∑ x,
        X (x_2, j) (x_1, j') *
          ((U : CMatrix a) x_1 x * star ((U : CMatrix a) x_2 x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_1 _ => ?_
        rw [Finset.sum_comm]
    _ =
      ∑ x_1, ∑ x_2,
        X (x_2, j) (x_1, j') *
          (∑ x, (U : CMatrix a) x_1 x * star ((U : CMatrix a) x_2 x)) := by
        simp [Finset.mul_sum]
    _ = ∑ x_1, ∑ x_2,
        X (x_2, j) (x_1, j') * (if x_1 = x_2 then 1 else 0) := by
        simp_rw [hrow]
    _ = ∑ i, X (i, j) (i, j') := by
        simp

theorem partialTraceB_local_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : Matrix.unitaryGroup a ℂ)
    (V : Matrix.unitaryGroup b ℂ) :
    partialTraceB (a := a) (b := b)
        (star (Matrix.kronecker (U : CMatrix a) (V : CMatrix b)) * X *
          Matrix.kronecker (U : CMatrix a) (V : CMatrix b)) =
      star (U : CMatrix a) * partialTraceB (a := a) (b := b) X *
        (U : CMatrix a) := by
  let K : CMatrix (Prod a b) := Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)
  let L : CMatrix (Prod a b) := Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)
  have hfactor :
      Matrix.kronecker (U : CMatrix a) (V : CMatrix b) = K * L := by
    -- 4.34: unfold the local `let`s explicitly; the default simpa no longer
    -- bridges `K * L` to the `kroneckerMap` normal form.
    simpa [K, L] using
      (Matrix.mul_kronecker_mul (U : CMatrix a) (1 : CMatrix a)
        (1 : CMatrix b) (V : CMatrix b))
  rw [hfactor]
  have houter :
      partialTraceB (a := a) (b := b) (star (K * L) * X * (K * L)) =
        partialTraceB (a := a) (b := b) (star K * X * K) := by
    rw [star_mul]
    simpa [K, L, Matrix.mul_assoc] using
      partialTraceB_right_unitary_conj (a := a) (b := b) (star K * X * K) V
  rw [houter]
  simpa [K] using partialTraceB_left_unitary_conj (a := a) (b := b) X U

theorem partialTraceA_local_unitary_conj
    {b : Type v} [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) (U : Matrix.unitaryGroup a ℂ)
    (V : Matrix.unitaryGroup b ℂ) :
    partialTraceA (a := a) (b := b)
        (star (Matrix.kronecker (U : CMatrix a) (V : CMatrix b)) * X *
          Matrix.kronecker (U : CMatrix a) (V : CMatrix b)) =
      star (V : CMatrix b) * partialTraceA (a := a) (b := b) X *
        (V : CMatrix b) := by
  let K : CMatrix (Prod a b) := Matrix.kronecker (U : CMatrix a) (1 : CMatrix b)
  let L : CMatrix (Prod a b) := Matrix.kronecker (1 : CMatrix a) (V : CMatrix b)
  have hfactor :
      Matrix.kronecker (U : CMatrix a) (V : CMatrix b) = K * L := by
    -- 4.34: unfold the local `let`s explicitly; the default simpa no longer
    -- bridges `K * L` to the `kroneckerMap` normal form.
    simpa [K, L] using
      (Matrix.mul_kronecker_mul (U : CMatrix a) (1 : CMatrix a)
        (1 : CMatrix b) (V : CMatrix b))
  rw [hfactor]
  have houter :
      partialTraceA (a := a) (b := b) (star (K * L) * X * (K * L)) =
        star (V : CMatrix b) *
          partialTraceA (a := a) (b := b) (star K * X * K) *
            (V : CMatrix b) := by
    rw [star_mul]
    simpa [K, L, Matrix.mul_assoc] using
      partialTraceA_right_unitary_conj (a := a) (b := b) (star K * X * K) V
  rw [houter]
  rw [partialTraceA_left_unitary_conj (a := a) (b := b) X U]

theorem kronecker_mem_unitaryGroup
    {b : Type v} [Fintype b] [DecidableEq b]
    (U : Matrix.unitaryGroup a ℂ) (V : Matrix.unitaryGroup b ℂ) :
    Matrix.kronecker (U : CMatrix a) (V : CMatrix b) ∈
      Matrix.unitaryGroup (Prod a b) ℂ := by
  exact kronecker_mem_unitary U.2 V.2

namespace Matrix

/-- Support domination for finite matrices, represented as kernel inclusion:
`M` is supported by `N` when every vector killed by `N` is also killed by
`M`.  For PSD matrices this is the finite-dimensional `M << N` condition
used in the reverse-Holder variational formula. -/
def Supports (M N : CMatrix a) : Prop :=
  ∀ v : a → ℂ, N.mulVec v = 0 → M.mulVec v = 0

omit [DecidableEq a] in
theorem Supports.refl (M : CMatrix a) : Supports M M :=
  fun _ h => h

omit [DecidableEq a] in
/-- Support domination is transitive. -/
theorem Supports.trans {M N P : CMatrix a}
    (hMN : Supports M N) (hNP : Supports N P) :
    Supports M P := by
  intro v hv
  exact hMN v (hNP v hv)

/-- A positive-definite right-hand matrix supports every matrix: its kernel is
zero. -/
theorem Supports.of_right_posDef (M N : CMatrix a) (hN : N.PosDef) :
    Supports M N := by
  intro v hv
  have hvzero : N.mulVec v = N.mulVec 0 := by
    simpa using hv
  have hv0 : v = 0 :=
    (Matrix.mulVec_injective_of_isUnit hN.isUnit) hvzero
  simp [hv0]

omit [DecidableEq a] in
/-- If multiplying on the right by `N` fixes `M`, then the right kernel of
`N` is contained in the right kernel of `M`. -/
theorem Supports.of_mul_right_eq_self {M N : CMatrix a}
    (h : M * N = M) :
    Supports M N := by
  intro v hv
  have hmul := congrArg (fun A : CMatrix a => Matrix.mulVec A v) h.symm
  calc
    Matrix.mulVec M v = Matrix.mulVec (M * N) v := by
      simpa using hmul
    _ = Matrix.mulVec M (Matrix.mulVec N v) := by
      rw [Matrix.mulVec_mulVec]
    _ = 0 := by
      simp [hv]

/-- Entrywise support domination for real diagonal matrices. -/
theorem Supports.diagonal_of_real_zero_imp_zero {d e : a → ℝ}
    (h : ∀ i, e i = 0 → d i = 0) :
    Supports
      (Matrix.diagonal fun i => ((d i : ℝ) : ℂ) : CMatrix a)
      (Matrix.diagonal fun i => ((e i : ℝ) : ℂ) : CMatrix a) := by
  intro v hv
  ext i
  have hi := congrFun hv i
  by_cases he : e i = 0
  · simp [Matrix.mulVec, dotProduct, Matrix.diagonal, h i he]
  · have heC : ((e i : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast he
    have hvi : v i = 0 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal, heC] using hi
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal, hvi]

variable {r : Type v} [Fintype r] [DecidableEq r]

/-- Rectangular isometry conjugation only adds zero eigenvalues.

This charpoly identity is the finite-dimensional spectral bridge needed when a
positive matrix is embedded as `V A Vᴴ` with `Vᴴ V = I`.  Downstream
power-trace invariance lemmas can combine it with the Hermitian eigenvalue
API; the proof itself is just Mathlib's rectangular `AB`/`BA` characteristic
polynomial identity. -/
theorem charpoly_isometry_conj
    (V : Matrix r a ℂ) (A : CMatrix a)
    (hV : Matrix.conjTranspose V * V = (1 : CMatrix a)) :
    Polynomial.X ^ Fintype.card a *
        (V * A * Matrix.conjTranspose V).charpoly =
      Polynomial.X ^ Fintype.card r * A.charpoly := by
  have h :=
    Matrix.charpoly_mul_comm' (A := V * A) (B := Matrix.conjTranspose V)
  have hleft : (V * A) * Matrix.conjTranspose V =
      V * A * Matrix.conjTranspose V := by
    simp [Matrix.mul_assoc]
  have hright : Matrix.conjTranspose V * (V * A) = A := by
    calc
      Matrix.conjTranspose V * (V * A) =
          (Matrix.conjTranspose V * V) * A := by
            rw [Matrix.mul_assoc]
      _ = (1 : CMatrix a) * A := by rw [hV]
      _ = A := by simp
  rw [hleft, hright] at h
  exact h

/-- The zero roots contributed by powers of `X` do not affect sums of positive
real powers of real parts. -/
theorem roots_X_pow_map_re_rpow_sum_zero (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ((Polynomial.X ^ n : ℂ[X]).roots.map (fun z : ℂ => z.re ^ p)).sum = 0 := by
  rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton]
  have hz : Complex.re 0 ^ p = (0 : ℝ) := by
    simpa using Real.zero_rpow (ne_of_gt hp)
  rw [hz]
  simp

/-- If two characteristic-polynomial identities differ only by powers of `X`,
then the positive real-power sums over their nonzero roots agree.

This is the root-level handoff for rectangular isometry embeddings: the
extra roots produced by `V A Vᴴ` are zeros, and positive powers kill them. -/
theorem roots_re_rpow_sum_eq_of_X_pow_mul_eq
    {P Q : ℂ[X]} {m n : ℕ} {p : ℝ} (hp : 0 < p)
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : Polynomial.X ^ m * P = Polynomial.X ^ n * Q) :
    (P.roots.map (fun z : ℂ => z.re ^ p)).sum =
      (Q.roots.map (fun z : ℂ => z.re ^ p)).sum := by
  have hXm : (Polynomial.X ^ m : ℂ[X]) ≠ 0 := by simp
  have hXn : (Polynomial.X ^ n : ℂ[X]) ≠ 0 := by simp
  have hleft_ne : (Polynomial.X ^ m : ℂ[X]) * P ≠ 0 := mul_ne_zero hXm hP
  have hright_ne : (Polynomial.X ^ n : ℂ[X]) * Q ≠ 0 := mul_ne_zero hXn hQ
  have hroots := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul hleft_ne, Polynomial.roots_mul hright_ne] at hroots
  have hsum :=
    congrArg (fun s : Multiset ℂ => (s.map (fun z : ℂ => z.re ^ p)).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add] at hsum
  rw [roots_X_pow_map_re_rpow_sum_zero m hp,
    roots_X_pow_map_re_rpow_sum_zero n hp] at hsum
  simpa using hsum

/-- Rectangular isometry conjugation as a non-unital star algebra homomorphism.

This is the right algebraic object for non-unital continuous functional
calculus: `X ↦ V X Vᴴ` preserves products and stars whenever `Vᴴ V = I`, but
it does not preserve the unit unless `V` is square unitary. -/
noncomputable def isometryConjNonUnitalStarAlgHom
    (V : Matrix r a ℂ) (hV : Matrix.conjTranspose V * V = (1 : CMatrix a)) :
    CMatrix a →⋆ₙₐ[ℂ] CMatrix r where
  toFun A := V * A * Matrix.conjTranspose V
  map_zero' := by simp
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by
    calc
      V * (A * B) * Matrix.conjTranspose V =
          V * A * (Matrix.conjTranspose V * V) * B * Matrix.conjTranspose V := by
            rw [hV]
            simp [Matrix.mul_assoc]
      _ = (V * A * Matrix.conjTranspose V) *
            (V * B * Matrix.conjTranspose V) := by
            simp [Matrix.mul_assoc]
  map_smul' c A := by
    ext i j
    simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  map_star' A := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Support domination is invariant under simultaneous unitary conjugation. -/
theorem Supports.unitary_conj {M N : CMatrix a} (h : Supports M N)
    (U : Matrix.unitaryGroup a ℂ) :
    Supports
      ((U : CMatrix a) * M * star (U : CMatrix a))
      ((U : CMatrix a) * N * star (U : CMatrix a)) := by
  intro v hv
  have hleft := congrArg (fun w => star (U : CMatrix a) *ᵥ w) hv
  have hN : N *ᵥ (star (U : CMatrix a) *ᵥ v) = 0 := by
    have hUU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
      Unitary.coe_star_mul_self U
    have hmat : star (U : CMatrix a) * ((U : CMatrix a) * N * star (U : CMatrix a)) =
        N * star (U : CMatrix a) := by
      calc
        star (U : CMatrix a) * ((U : CMatrix a) * N * star (U : CMatrix a))
            = (star (U : CMatrix a) * ((U : CMatrix a) * N)) *
                star (U : CMatrix a) := by noncomm_ring
        _ = ((star (U : CMatrix a) * (U : CMatrix a)) * N) *
                star (U : CMatrix a) := by rw [← Matrix.mul_assoc]
        _ = N * star (U : CMatrix a) := by rw [hUU, Matrix.one_mul]
    simpa [Matrix.mulVec_mulVec, hmat] using hleft
  have hM : M *ᵥ (star (U : CMatrix a) *ᵥ v) = 0 :=
    h (star (U : CMatrix a) *ᵥ v) hN
  have hright := congrArg (fun w => (U : CMatrix a) *ᵥ w) hM
  have hUU : (U : CMatrix a) * star (U : CMatrix a) = 1 :=
    Unitary.coe_mul_star_self U
  have hmat : (U : CMatrix a) * (M * star (U : CMatrix a)) =
      (U : CMatrix a) * M * star (U : CMatrix a) := by
    rw [Matrix.mul_assoc]
  simpa [Matrix.mulVec_mulVec, hmat, hUU] using hright

end Matrix

/-- Each row of a finite unitary matrix has squared entry norms summing to one. -/
theorem unitary_row_normSq_sum (U : Matrix.unitaryGroup a ℂ) (i : a) :
    ∑ j, Complex.normSq ((U : CMatrix a) i j) = 1 := by
  have hunit : (U : CMatrix a) * star (U : CMatrix a) = 1 := by
    exact Unitary.coe_mul_star_self U
  have hij := congrFun (congrFun hunit i) i
  have hre := congrArg Complex.re hij
  -- 4.34: the goal-side `Complex.normSq` no longer unfolds under the default
  -- simp set; expand it explicitly.
  simpa [Matrix.mul_apply, Matrix.one_apply, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_apply, mul_comm] using hre

/-- Each column of a finite unitary matrix has squared entry norms summing to one. -/
theorem unitary_col_normSq_sum (U : Matrix.unitaryGroup a ℂ) (j : a) :
    ∑ i, Complex.normSq ((U : CMatrix a) i j) = 1 := by
  have hunit : star (U : CMatrix a) * (U : CMatrix a) = 1 := by
    exact Unitary.coe_star_mul_self U
  have hij := congrFun (congrFun hunit j) j
  have hre := congrArg Complex.re hij
  -- 4.34: the goal-side `Complex.normSq` no longer unfolds under the default
  -- simp set; expand it explicitly.
  simpa [Matrix.mul_apply, Matrix.one_apply, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_apply, mul_comm] using hre

/-- A PSD matrix diagonal entry is the convex spectral average determined by
the corresponding eigenvector-unitary row. -/
theorem posSemidef_diagonal_re_eq_eigenvalue_weighted_sum
    {B : CMatrix a} (hB : B.PosSemidef) (i : a) :
    (B i i).re =
      ∑ j, hB.isHermitian.eigenvalues j *
        Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hB.isHermitian.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal
    (fun j => ((hB.isHermitian.eigenvalues j : ℝ) : ℂ))
  have hBdiag : B = (U : CMatrix a) * D * (U⁻¹ : Matrix.unitaryGroup a ℂ) := by
    have hspec := hB.isHermitian.spectral_theorem
    -- 4.34: `spectral_theorem` now states the diagonal with
    -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
    -- pointwise coercion used here.
    rw [show (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) =
          (fun i => ((hB.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
    simpa [U, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hspec
  have hentry := congrFun (congrFun hBdiag i) i
  have hre := congrArg Complex.re hentry
  -- 4.34: expand the goal-side `Complex.normSq` explicitly.
  simpa [U, D, Matrix.mul_apply, Matrix.diagonal, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_apply, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    using hre

/-- Diagonal entries of a PSD matrix are nonnegative in real part. -/
theorem posSemidef_diagonal_re_nonneg {B : CMatrix a} (hB : B.PosSemidef) (i : a) :
    0 ≤ (B i i).re := by
  rw [posSemidef_diagonal_re_eq_eigenvalue_weighted_sum hB i]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (hB.eigenvalues_nonneg j) (Complex.normSq_nonneg _)

/-- A PSD matrix with a zero diagonal entry has the corresponding row and
column equal to zero. This is the finite-dimensional kernel fact used when a
supported input is moved into the spectral basis of a singular reference. -/
theorem posSemidef_zero_diag_zero_row_col
    {A : CMatrix a} (hA : A.PosSemidef) {i : a} (hii : A i i = 0) (j : a) :
    A i j = 0 ∧ A j i = 0 := by
  classical
  set e : a → ℂ := Pi.single i 1 with he
  have hei : e i = (1 : ℂ) := by
    rw [he, Pi.single_apply, if_pos rfl]
  have hek : ∀ k, k ≠ i → e k = 0 := fun k hk => by
    rw [he, Pi.single_apply, if_neg hk]
  have hmulVec : Matrix.mulVec A e = fun k => A k i := by
    ext k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hei]
    · intro m _ hm
      simp [hek m hm]
    · simp [hei]
  have hform : dotProduct (star e) (Matrix.mulVec A e) = A i i := by
    rw [hmulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hei]
    · intro k _ hk
      simp [hek k hk]
    · simp [hei]
  have hcol : Matrix.mulVec A e = 0 :=
    (hA.dotProduct_mulVec_zero_iff e).mp
      (show dotProduct (star e) (Matrix.mulVec A e) = 0 by rw [hform, hii])
  have hji : A j i = 0 := by
    have h1 : (fun k => A k i) j = 0 := by
      rw [← hmulVec, hcol]
      simp
    exact h1
  refine ⟨?_, hji⟩
  have hherm : star A = A := hA.isHermitian.eq
  have hij : A i j = star (A j i) := by
    rw [show A i j = star A i j from by rw [hherm], Matrix.star_apply A i j]
  rw [hij, hji, star_zero]

/-- Real zero diagonal form of `posSemidef_zero_diag_zero_row_col`. -/
theorem posSemidef_zero_diag_re_zero_row_col
    {A : CMatrix a} (hA : A.PosSemidef) {i : a}
    (hii : (A i i).re = 0) (j : a) :
    A i j = 0 ∧ A j i = 0 := by
  have hdiag_nonneg : 0 ≤ A i i := Matrix.PosSemidef.diag_nonneg hA (i := i)
  have hdiag_im : (A i i).im = 0 := (Complex.nonneg_iff.mp hdiag_nonneg).2.symm
  have hdiag : A i i = 0 := by
    apply Complex.ext
    · simpa using hii
    · simpa using hdiag_im
  exact posSemidef_zero_diag_zero_row_col hA hdiag j

/-- Trace pairing with a PSD left factor, expanded in that factor's eigenbasis. -/
theorem posSemidef_trace_mul_eq_eigenvalue_conjugate_diag_sum
    {M B : CMatrix a} (hM : M.PosSemidef) :
    ((M * B).trace).re =
      ∑ i, hM.isHermitian.eigenvalues i *
        ((star (hM.isHermitian.eigenvectorUnitary : CMatrix a) * B *
          (hM.isHermitian.eigenvectorUnitary : CMatrix a)) i i).re := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hM.isHermitian.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal
    (fun i => ((hM.isHermitian.eigenvalues i : ℝ) : ℂ))
  let B' : CMatrix a := star (U : CMatrix a) * B * (U : CMatrix a)
  have hMdiag : M = (U : CMatrix a) * D * (U⁻¹ : Matrix.unitaryGroup a ℂ) := by
    have hspec := hM.isHermitian.spectral_theorem
    -- 4.34: `spectral_theorem` now states the diagonal with
    -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
    -- pointwise coercion used here.
    rw [show (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) =
          (fun i => ((hM.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
    simpa [U, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hspec
  have htrace :
      (M * B).trace = (D * B').trace := by
    calc
      (M * B).trace =
          (((U : CMatrix a) * D * (U⁻¹ : Matrix.unitaryGroup a ℂ)) * B).trace := by
            rw [hMdiag]
      _ = (((U : CMatrix a) * (D * (star (U : CMatrix a) * B)))).trace := by
            rw [Matrix.mul_assoc]
            simp [Matrix.mul_assoc]
      _ = ((D * (star (U : CMatrix a) * B)) * (U : CMatrix a)).trace := by
            exact Matrix.trace_mul_comm (U : CMatrix a)
              (D * (star (U : CMatrix a) * B))
      _ = (D * B').trace := by
            simp [B', Matrix.mul_assoc]
  have hdiag :
      (D * B').trace =
        ∑ i, ((hM.isHermitian.eigenvalues i : ℝ) : ℂ) * B' i i := by
    simp [D, Matrix.trace, Matrix.diagonal_mul]
  have hre := congrArg Complex.re (htrace.trans hdiag)
  simpa [U, B', Complex.mul_re] using hre

/-- Jensen bound for PSD diagonal entries: the `q`-power of a diagonal entry is
bounded by the matching convex combination of spectral `q`-powers. -/
theorem posSemidef_diagonal_re_rpow_le_eigenvalue_weighted_rpow
    {B : CMatrix a} (hB : B.PosSemidef) {q : ℝ} (hq : 1 ≤ q) (i : a) :
    (B i i).re ^ q ≤
      ∑ j, Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
        hB.isHermitian.eigenvalues j ^ q := by
  classical
  let w : a → ℝ := fun j =>
    Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j)
  let evals : a → ℝ := fun j => hB.isHermitian.eigenvalues j
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset a), 0 ≤ w j := by
    intro j _
    exact Complex.normSq_nonneg _
  have hw_sum : ∑ j ∈ (Finset.univ : Finset a), w j = 1 := by
    simpa [w] using unitary_row_normSq_sum hB.isHermitian.eigenvectorUnitary i
  have hevals_mem : ∀ j ∈ (Finset.univ : Finset a), evals j ∈ Set.Ici (0 : ℝ) := by
    intro j _
    exact hB.eigenvalues_nonneg j
  have hjensen :=
    (convexOn_rpow hq).map_sum_le
      (t := (Finset.univ : Finset a)) (w := w) (p := evals)
      hw_nonneg hw_sum hevals_mem
  have hdiag :
      (B i i).re = ∑ j ∈ (Finset.univ : Finset a), w j * evals j := by
    simpa [w, evals, mul_comm] using
      posSemidef_diagonal_re_eq_eigenvalue_weighted_sum hB i
  rw [hdiag]
  simpa [w, evals, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hjensen

/-- Concave Jensen bound for PSD diagonal entries in the range `0 ≤ p ≤ 1`:
the spectral `p`-power average of a diagonal entry is bounded by the
`p`-power of that diagonal entry. -/
theorem eigenvalue_weighted_rpow_le_posSemidef_diagonal_re_rpow
    {B : CMatrix a} (hB : B.PosSemidef) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : a) :
    (∑ j, Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
        hB.isHermitian.eigenvalues j ^ p) ≤
      (B i i).re ^ p := by
  classical
  let w : a → ℝ := fun j =>
    Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j)
  let evals : a → ℝ := fun j => hB.isHermitian.eigenvalues j
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset a), 0 ≤ w j := by
    intro j _
    exact Complex.normSq_nonneg _
  have hw_sum : ∑ j ∈ (Finset.univ : Finset a), w j = 1 := by
    simpa [w] using unitary_row_normSq_sum hB.isHermitian.eigenvectorUnitary i
  have hevals_mem : ∀ j ∈ (Finset.univ : Finset a), evals j ∈ Set.Ici (0 : ℝ) := by
    intro j _
    exact hB.eigenvalues_nonneg j
  have hjensen :=
    (Real.concaveOn_rpow hp0 hp1).le_map_sum
      (t := (Finset.univ : Finset a)) (w := w) (p := evals)
      hw_nonneg hw_sum hevals_mem
  have hdiag :
      (B i i).re = ∑ j ∈ (Finset.univ : Finset a), w j * evals j := by
    simpa [w, evals, mul_comm] using
      posSemidef_diagonal_re_eq_eigenvalue_weighted_sum hB i
  rw [hdiag]
  simpa [w, evals, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hjensen

/-- Real powers of positive semidefinite matrices are positive semidefinite. -/
theorem cMatrix_rpow_posSemidef {s : ℝ} {A : CMatrix a}
    (_hA : A.PosSemidef) :
    (CFC.rpow A s).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := s))

/-- Power-of-power reduction for PSD matrices and nonnegative exponents. -/
theorem cMatrix_rpow_rpow_of_nonneg {A : CMatrix a} (hA : A.PosSemidef)
    {r t s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r * t = s) :
    CFC.rpow (CFC.rpow A r) t = CFC.rpow A s := by
  rw [show CFC.rpow (CFC.rpow A r) t = CFC.rpow A (r * t) by
    exact CFC.rpow_rpow_of_exponent_nonneg A r t hr ht
      (Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hrt]

/-- The real spectrum of a real diagonal complex matrix is its diagonal range. -/
theorem spectrum_real_diagonal_ofReal
    (d : a → ℝ) :
    spectrum ℝ (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) = Set.range d := by
  ext r
  rw [← spectrum.algebraMap_mem_iff ℂ]
  change (r : ℂ) ∈ spectrum ℂ (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) ↔
    r ∈ Set.range d
  rw [spectrum_diagonal]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Complex.ofReal_injective hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- Polynomial functional calculus is entrywise on real diagonal matrices. -/
theorem aeval_diagonal_ofReal
    (d : a → ℝ) (p : Polynomial ℝ) :
    aeval (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) p =
      Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) := by
  let dC : a → ℂ := fun i => (d i : ℂ)
  change aeval (Matrix.diagonal dC) p =
    Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ))
  rw [show Matrix.diagonal dC = Matrix.diagonalAlgHom (R := ℝ) dC by rfl]
  rw [Polynomial.aeval_algHom (Matrix.diagonalAlgHom (R := ℝ)) dC]
  rw [Polynomial.aeval_pi]
  ext i j
  by_cases h : i = j
  · subst j
    simpa [Matrix.diagonal, dC, Polynomial.aeval_def] using
      (Polynomial.eval₂_at_apply (p := p) (algebraMap ℝ ℂ) (d i))
  · simp [Matrix.diagonal, h]

/-- Continuous functional calculus is entrywise on real diagonal matrices. -/
theorem cfc_diagonal_ofReal
    (d : a → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) =
      Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) := by
  classical
  obtain ⟨p, hp⟩ :=
    (Polynomial.exists_eval_eq_iff d (fun i => f (d i))).mpr (by
      intro i j hij
      simp [hij])
  calc
    cfc f (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) =
        cfc p.eval (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) := by
      apply cfc_congr
      intro x hx
      rw [spectrum_real_diagonal_ofReal d] at hx
      rcases hx with ⟨i, rfl⟩
      exact (hp i).symm
    _ = aeval (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) p := by
      exact cfc_polynomial (q := p)
        (a := (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a))
        (ha := by
          rw [isSelfAdjoint_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
          ext i j
          by_cases h : i = j
          · subst j
            simp
          · simp [Matrix.diagonal, h])
    _ = Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) := by
      rw [aeval_diagonal_ofReal d p]
      ext i j
      by_cases h : i = j
      · subst j
        simp [hp i]
      · simp [Matrix.diagonal, h]

/-- Real powers of nonnegative real diagonal matrices are entrywise powers. -/
theorem cMatrix_rpow_diagonal_ofReal
    (d : a → ℝ) (hd : ∀ i, 0 ≤ d i) (s : ℝ) :
    CFC.rpow (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) s =
      Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) := by
  change ((Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) ^ s) =
    Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ))
  have hnonneg : 0 ≤ (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a) :=
    Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosSemidef.diagonal (d := fun i => (d i : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ (d i : ℂ)
        exact_mod_cast hd i))
  rw [CFC.rpow_eq_cfc_real (a := (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a))
    (y := s) hnonneg]
  exact cfc_diagonal_ofReal d (fun x => x ^ s)

/-- The real spectrum of a unitary conjugate of a real diagonal complex matrix
is still the diagonal range. -/
theorem spectrum_real_unitary_conj_diagonal_ofReal
    (U : Matrix.unitaryGroup a ℂ) (d : a → ℝ) :
    spectrum ℝ
      ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) = Set.range d := by
  let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
  have hspec :
      spectrum ℝ
        ((Unitary.conjStarAlgAut ℂ (CMatrix a) U) D) =
          spectrum ℝ D := by
    exact AlgEquiv.spectrum_eq
      ((Unitary.conjStarAlgAut ℂ (CMatrix a) U).restrictScalars ℝ) D
  calc
    spectrum ℝ
      ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) =
        spectrum ℝ ((Unitary.conjStarAlgAut ℂ (CMatrix a) U) D) := by
          simp [D, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
    _ = spectrum ℝ D := hspec
    _ = Set.range d := spectrum_real_diagonal_ofReal d

/-- Polynomial functional calculus is transported by a fixed unitary
conjugation on real diagonal matrices. -/
theorem aeval_unitary_conj_diagonal_ofReal
    (U : Matrix.unitaryGroup a ℂ) (d : a → ℝ) (p : Polynomial ℝ) :
    aeval ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) p =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
  let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
  have hmap :
      (Unitary.conjStarAlgAut ℂ (CMatrix a) U)
        (aeval D p) =
        aeval ((Unitary.conjStarAlgAut ℂ (CMatrix a) U) D) p := by
    simpa using
      (Polynomial.aeval_algHom_apply
        ((Unitary.conjStarAlgAut ℂ (CMatrix a) U).restrictScalars ℝ)
          D p).symm
  have hdiag := aeval_diagonal_ofReal d p
  calc
    aeval ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) p =
        aeval ((Unitary.conjStarAlgAut ℂ (CMatrix a) U) D) p := by
          simp [D, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
    _ = (Unitary.conjStarAlgAut ℂ (CMatrix a) U) (aeval D p) := hmap.symm
    _ = (Unitary.conjStarAlgAut ℂ (CMatrix a) U)
          (Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ))) := by
          rw [hdiag]
    _ = (U : CMatrix a) *
        Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
          simp [Unitary.conjStarAlgAut_apply]

/-- Continuous functional calculus, in finite-dimensional matrix form, is
entrywise on a real diagonal matrix after a fixed unitary conjugation.  The
proof uses polynomial interpolation on the finite spectrum, so it is valid for
functions such as negative real powers at zero-spectrum points. -/
theorem cfc_unitary_conj_diagonal_ofReal
    (U : Matrix.unitaryGroup a ℂ) (d : a → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
  classical
  obtain ⟨p, hp⟩ :=
    (Polynomial.exists_eval_eq_iff d (fun i => f (d i))).mpr (by
      intro i j hij
      simp [hij])
  calc
    cfc f ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) =
        cfc p.eval ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
          star (U : CMatrix a)) := by
      apply cfc_congr
      intro x hx
      rw [spectrum_real_unitary_conj_diagonal_ofReal U d] at hx
      rcases hx with ⟨i, rfl⟩
      exact (hp i).symm
    _ = aeval ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
          star (U : CMatrix a)) p := by
      exact cfc_polynomial (q := p)
        (a := ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
          star (U : CMatrix a)))
        (ha := by
          let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
          have hDself : star D = D := by
            ext i j
            by_cases h : i = j
            · subst j
              simp [D, Matrix.diagonal]
            · have hji : j ≠ i := Ne.symm h
              simp [D, Matrix.diagonal, h, hji]
          rw [isSelfAdjoint_iff]
          change star ((U : CMatrix a) * D * star (U : CMatrix a)) =
            (U : CMatrix a) * D * star (U : CMatrix a)
          calc
            star ((U : CMatrix a) * D * star (U : CMatrix a))
                = star (star (U : CMatrix a)) * star D * star (U : CMatrix a) := by
                  simp [star_mul, Matrix.mul_assoc]
            _ = (U : CMatrix a) * D * star (U : CMatrix a) := by
                  rw [hDself]
                  simp)
    _ = (U : CMatrix a) *
        Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
      rw [aeval_unitary_conj_diagonal_ofReal U d p]
      ext i j
      simp [hp]

/-- Real powers of a unitary conjugate of a nonnegative real diagonal matrix
are computed in the same diagonalizing basis for every real exponent. -/
theorem cMatrix_rpow_unitary_conj_diagonal_ofReal
    (U : Matrix.unitaryGroup a ℂ) (d : a → ℝ) (hd : ∀ i, 0 ≤ d i) (s : ℝ) :
    CFC.rpow ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) s =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
  change (((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) ^ s) =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) *
        star (U : CMatrix a)
  have hdiag : (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a).PosSemidef :=
    Matrix.PosSemidef.diagonal (d := fun i => (d i : ℂ)) (by
      intro i
      change (0 : ℂ) ≤ (d i : ℂ)
      exact_mod_cast hd i)
  have hnonneg :
      0 ≤ ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) :=
    Matrix.nonneg_iff_posSemidef.mpr
      (hdiag.mul_mul_conjTranspose_same (U : CMatrix a))
  rw [CFC.rpow_eq_cfc_real
    (a := ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
      star (U : CMatrix a))) (y := s) hnonneg]
  exact cfc_unitary_conj_diagonal_ofReal U d (fun x => x ^ s)

/-- Trace of a unitary conjugate of a real diagonal matrix. -/
theorem trace_unitary_conj_diagonal_ofReal_re
    (U : Matrix.unitaryGroup a ℂ) (d : a → ℝ) :
    (((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)).trace).re = ∑ i, d i := by
  let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
  have hUU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  have htrace :
      (((U : CMatrix a) * D * star (U : CMatrix a)).trace) =
        D.trace := by
    calc
      (((U : CMatrix a) * D * star (U : CMatrix a)).trace)
          = (star (U : CMatrix a) * ((U : CMatrix a) * D)).trace := by
              exact Matrix.trace_mul_comm ((U : CMatrix a) * D) (star (U : CMatrix a))
      _ = D.trace := by
              rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [htrace]
  simp [D, Matrix.trace_diagonal]

/-- Trace pairing of two real diagonal matrices conjugated by the same unitary. -/
theorem trace_mul_unitary_conj_diagonal_ofReal_re
    (U : Matrix.unitaryGroup a ℂ) (d e : a → ℝ) :
    ((((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) *
      ((U : CMatrix a) * (Matrix.diagonal fun i => (e i : ℂ)) *
        star (U : CMatrix a))).trace).re = ∑ i, d i * e i := by
  let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
  let E : CMatrix a := Matrix.diagonal fun i => (e i : ℂ)
  have hUU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  have hprod :
      ((U : CMatrix a) * D * star (U : CMatrix a)) *
        ((U : CMatrix a) * E * star (U : CMatrix a)) =
          (U : CMatrix a) * (D * E) * star (U : CMatrix a) := by
    calc
      ((U : CMatrix a) * D * star (U : CMatrix a)) *
        ((U : CMatrix a) * E * star (U : CMatrix a))
          = (U : CMatrix a) * D * (star (U : CMatrix a) * (U : CMatrix a)) *
              E * star (U : CMatrix a) := by noncomm_ring
      _ = (U : CMatrix a) * (D * E) * star (U : CMatrix a) := by
              rw [hUU]
              noncomm_ring
  calc
    ((((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) *
      ((U : CMatrix a) * (Matrix.diagonal fun i => (e i : ℂ)) *
        star (U : CMatrix a))).trace).re
        = (((U : CMatrix a) * (D * E) * star (U : CMatrix a)).trace).re := by
            rw [hprod]
    _ = ∑ i, d i * e i := by
            have hDE :
                D * E = Matrix.diagonal (fun i => (((d i * e i : ℝ)) : ℂ)) := by
              dsimp [D, E]
              rw [Matrix.diagonal_mul_diagonal]
              ext i j
              simp [Complex.ofReal_mul]
            rw [hDE]
            simpa using trace_unitary_conj_diagonal_ofReal_re U (fun i => d i * e i)

/-- Real powers of a PSD matrix are diagonalized by the same eigenbasis, with
entrywise real powers of the eigenvalues. -/
theorem cMatrix_rpow_eq_eigenbasis_diagonal
    {A : CMatrix a} (hA : A.PosSemidef) (s : ℝ) :
    CFC.rpow A s =
      (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : CMatrix a) := by
  change A ^ s =
      (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : CMatrix a)
  rw [CFC.rpow_eq_cfc_real (a := A) (y := s)
    (ha := Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hA.isHermitian.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def]

/-- Finite-dimensional complex powers of a positive-definite matrix, expressed
in its spectral basis.

This is the matrix-valued analytic family needed for Riesz-Thorin style
interpolation. The real-axis compatibility theorem below connects it back to
the repository's existing `CFC.rpow` API. -/
def cMatrixPosDefComplexPower
    (A : CMatrix a) (hA : A.PosDef) (z : ℂ) : CMatrix a :=
  (hA.posSemidef.isHermitian.eigenvectorUnitary : CMatrix a) *
    Matrix.diagonal
      (fun i =>
        Complex.exp (z * ((Real.log (hA.posSemidef.isHermitian.eigenvalues i) : ℝ) : ℂ))) *
      star (hA.posSemidef.isHermitian.eigenvectorUnitary : CMatrix a)

/-- The positive-definite complex-power path is complex differentiable as a
matrix-valued function. -/
theorem cMatrixPosDefComplexPower_differentiable
    {A : CMatrix a} (hA : A.PosDef) :
    Differentiable ℂ (fun z : ℂ => cMatrixPosDefComplexPower A hA z) := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let D : ℂ → CMatrix a := fun z =>
    Matrix.diagonal
      (fun i =>
        Complex.exp (z * ((Real.log (hA.posSemidef.isHermitian.eigenvalues i) : ℝ) : ℂ)))
  have hD : Differentiable ℂ D := by
    apply differentiable_pi.2
    intro i
    apply differentiable_pi.2
    intro j
    by_cases hij : i = j
    · subst j
      simp [D, Matrix.diagonal]
    · simp [D, Matrix.diagonal, hij]
  change Differentiable ℂ fun z : ℂ => (U : CMatrix a) * D z * star (U : CMatrix a)
  have hD_entry (r c : a) : Differentiable ℂ fun z : ℂ => D z r c := by
    exact differentiable_pi.mp (differentiable_pi.mp hD r) c
  apply differentiable_pi.2
  intro i
  apply differentiable_pi.2
  intro j
  simp only [Matrix.mul_apply]
  have houter' : Differentiable ℂ
      (∑ x, fun z : ℂ => (∑ y, (U : CMatrix a) i y * D z y x) *
        star (U : CMatrix a) x j) :=
    Differentiable.sum (u := Finset.univ)
      (A := fun x z => (∑ y, (U : CMatrix a) i y * D z y x) *
        star (U : CMatrix a) x j)
      (fun x _ => by
        have hinner' : Differentiable ℂ
            (∑ y, fun z : ℂ => (U : CMatrix a) i y * D z y x) :=
          Differentiable.sum (u := Finset.univ)
            (A := fun y z => (U : CMatrix a) i y * D z y x)
            (fun y _ => (hD_entry y x).const_mul ((U : CMatrix a) i y))
        have hinner : Differentiable ℂ fun z : ℂ =>
            ∑ y, (U : CMatrix a) i y * D z y x := by
          convert hinner' using 1
          ext z
          simp
        exact hinner.mul_const (star (U : CMatrix a) x j))
  convert! houter' using 1
  ext z
  simp

/-- Positive-definite complex powers are differentiable along every complex
affine path `z ↦ m * z + c`.

This avoids instance ambiguity when composing matrix-valued complex powers with
scalar affine maps in downstream interpolation proofs. -/
theorem cMatrixPosDefComplexPower_affine_differentiable
    {A : CMatrix a} (hA : A.PosDef) (m c : ℂ) :
    Differentiable ℂ fun z : ℂ => cMatrixPosDefComplexPower A hA (m * z + c) := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let D : ℂ → CMatrix a := fun z =>
    Matrix.diagonal
      (fun i =>
        Complex.exp
          ((m * z + c) *
            ((Real.log (hA.posSemidef.isHermitian.eigenvalues i) : ℝ) : ℂ)))
  have hD : Differentiable ℂ D := by
    apply differentiable_pi.2
    intro i
    apply differentiable_pi.2
    intro j
    by_cases hij : i = j
    · subst j
      simp [D, Matrix.diagonal]
      fun_prop
    · simp [D, Matrix.diagonal, hij]
  change Differentiable ℂ fun z : ℂ => (U : CMatrix a) * D z * star (U : CMatrix a)
  have hD_entry (r c' : a) : Differentiable ℂ fun z : ℂ => D z r c' := by
    exact differentiable_pi.mp (differentiable_pi.mp hD r) c'
  apply differentiable_pi.2
  intro i
  apply differentiable_pi.2
  intro j
  simp only [Matrix.mul_apply]
  have houter' : Differentiable ℂ
      (∑ x, fun z : ℂ => (∑ y, (U : CMatrix a) i y * D z y x) *
        star (U : CMatrix a) x j) :=
    Differentiable.sum (u := Finset.univ)
      (A := fun x z => (∑ y, (U : CMatrix a) i y * D z y x) *
        star (U : CMatrix a) x j)
      (fun x _ => by
        have hinner' : Differentiable ℂ
            (∑ y, fun z : ℂ => (U : CMatrix a) i y * D z y x) :=
          Differentiable.sum (u := Finset.univ)
            (A := fun y z => (U : CMatrix a) i y * D z y x)
            (fun y _ => (hD_entry y x).const_mul ((U : CMatrix a) i y))
        have hinner : Differentiable ℂ fun z : ℂ =>
            ∑ y, (U : CMatrix a) i y * D z y x := by
          convert hinner' using 1
          ext z
          simp
        exact hinner.mul_const (star (U : CMatrix a) x j))
  convert! houter' using 1
  ext z
  simp

/-- On real exponents, the spectral complex-power family is exactly
`CFC.rpow`. -/
theorem cMatrixPosDefComplexPower_ofReal
    {A : CMatrix a} (hA : A.PosDef) (s : ℝ) :
    cMatrixPosDefComplexPower A hA (s : ℂ) = CFC.rpow A s := by
  unfold cMatrixPosDefComplexPower
  rw [cMatrix_rpow_eq_eigenbasis_diagonal hA.posSemidef s]
  have hdiag :
      Matrix.diagonal
          (fun i =>
            Complex.exp
              ((s : ℂ) *
                ((Real.log (hA.posSemidef.isHermitian.eigenvalues i) : ℝ) : ℂ))) =
        Matrix.diagonal
          (fun i => ((hA.posSemidef.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hpos : 0 < hA.posSemidef.isHermitian.eigenvalues i := hA.eigenvalues_pos i
      have harg :
          (s : ℂ) * ((Real.log (hA.posSemidef.isHermitian.eigenvalues i) : ℝ) : ℂ) =
            ((Real.log (hA.posSemidef.isHermitian.eigenvalues i) * s : ℝ) : ℂ) := by
        norm_num [mul_comm]
      simp [Matrix.diagonal, harg, Real.rpow_def_of_pos hpos, Complex.ofReal_exp]
    · simp [Matrix.diagonal, hij]
  rw [hdiag]

/-- Positive-definite complex powers multiply by adding exponents.

This is the source-aligned algebraic rule needed to factor the Beigi endpoint
weighted map into imaginary unitary rotations and the real unital CP endpoint.
-/
theorem cMatrixPosDefComplexPower_add
    {A : CMatrix a} (hA : A.PosDef) (z w : ℂ) :
    cMatrixPosDefComplexPower A hA z *
        cMatrixPosDefComplexPower A hA w =
      cMatrixPosDefComplexPower A hA (z + w) := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.posSemidef.isHermitian.eigenvalues
  let Z : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
  let W : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (w * ((Real.log (d i) : ℝ) : ℂ)))
  let ZW : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp ((z + w) * ((Real.log (d i) : ℝ) : ℂ)))
  have hdiag : Z * W = ZW := by
    ext i j
    by_cases hij : i = j
    · subst j
      have harg :
          z * ((Real.log (d i) : ℝ) : ℂ) +
              w * ((Real.log (d i) : ℝ) : ℂ) =
            (z + w) * ((Real.log (d i) : ℝ) : ℂ) := by ring
      have hmul :
          Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) *
              Complex.exp (w * ((Real.log (d i) : ℝ) : ℂ)) =
            Complex.exp ((z + w) * ((Real.log (d i) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, harg]
      simpa [Z, W, ZW, Matrix.mul_apply, Matrix.diagonal] using hmul
    · simp [Z, W, ZW, Matrix.mul_apply, Matrix.diagonal, hij]
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  change ((U : CMatrix a) * Z * star (U : CMatrix a)) *
      ((U : CMatrix a) * W * star (U : CMatrix a)) =
    (U : CMatrix a) * ZW * star (U : CMatrix a)
  calc
    ((U : CMatrix a) * Z * star (U : CMatrix a)) *
        ((U : CMatrix a) * W * star (U : CMatrix a)) =
        (U : CMatrix a) * (Z * W) * star (U : CMatrix a) := by
          calc
            ((U : CMatrix a) * Z * star (U : CMatrix a)) *
                ((U : CMatrix a) * W * star (U : CMatrix a)) =
                (U : CMatrix a) * Z * (star (U : CMatrix a) *
                  (U : CMatrix a)) * W * star (U : CMatrix a) := by
                    noncomm_ring
            _ = (U : CMatrix a) * Z * 1 * W * star (U : CMatrix a) := by
                  rw [hUstarU]
            _ = (U : CMatrix a) * (Z * W) * star (U : CMatrix a) := by
                  simp [Matrix.mul_assoc]
    _ = (U : CMatrix a) * ZW * star (U : CMatrix a) := by rw [hdiag]

/-- Complex powers satisfy the boundary identity
`(A^z)ᴴ A^z = A^(2 Re z)` for positive-definite matrices.

This is the finite-dimensional matrix-power endpoint used by the
Riesz-Thorin interpolation route. -/
theorem cMatrixPosDefComplexPower_star_mul_self
    {A : CMatrix a} (hA : A.PosDef) (z : ℂ) :
    star (cMatrixPosDefComplexPower A hA z) *
        cMatrixPosDefComplexPower A hA z =
      CFC.rpow A (2 * z.re) := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.posSemidef.isHermitian.eigenvalues
  let D : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
  have hDpow :
      star D * D =
        Matrix.diagonal (fun i => ((d i ^ (2 * z.re) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hpos : 0 < d i := hA.eigenvalues_pos i
      have harg_re : (z * ((Real.log (d i) : ℝ) : ℂ)).re = z.re * Real.log (d i) := by
        simp [Complex.mul_re]
      have hnormSq :
          Complex.normSq (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) =
            d i ^ (2 * z.re) := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, harg_re]
        calc
          (Real.exp (z.re * Real.log (d i))) ^ 2 =
              Real.exp (Real.log (d i) * (2 * z.re)) := by
                rw [sq, ← Real.exp_add]
                congr 1
                ring
          _ = d i ^ (2 * z.re) := by
                rw [Real.rpow_def_of_pos hpos]
      have hstar_mul :
          (starRingEnd ℂ) (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) *
              Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) =
            ((d i ^ (2 * z.re) : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self]
        exact_mod_cast hnormSq
      simpa [D, Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply] using hstar_mul
    · have hji : ¬ j = i := fun h => hij h.symm
      simp [D, Matrix.mul_apply, Matrix.diagonal, hij, hji]
  have hUct : Matrix.conjTranspose (U : CMatrix a) = star (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose]
  have hstarUct : Matrix.conjTranspose (star (U : CMatrix a)) = (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
  have hDct : Matrix.conjTranspose D = star D := by
    rw [← Matrix.star_eq_conjTranspose]
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  change Matrix.conjTranspose ((U : CMatrix a) * D * star (U : CMatrix a)) *
      ((U : CMatrix a) * D * star (U : CMatrix a)) = CFC.rpow A (2 * z.re)
  calc
    Matrix.conjTranspose ((U : CMatrix a) * D * star (U : CMatrix a)) *
        ((U : CMatrix a) * D * star (U : CMatrix a)) =
        (U : CMatrix a) * (star D * D) * star (U : CMatrix a) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          rw [hstarUct, hDct, hUct]
          have hcollapse :
              star (U : CMatrix a) *
                  ((U : CMatrix a) * (D * star (U : CMatrix a))) =
                D * star (U : CMatrix a) := by
            calc
              star (U : CMatrix a) *
                  ((U : CMatrix a) * (D * star (U : CMatrix a))) =
                  (star (U : CMatrix a) * (U : CMatrix a)) *
                    (D * star (U : CMatrix a)) := by
                    rw [Matrix.mul_assoc]
              _ = 1 * (D * star (U : CMatrix a)) := by rw [hUstarU]
              _ = D * star (U : CMatrix a) := by rw [Matrix.one_mul]
          calc
            (U : CMatrix a) * (star D * star (U : CMatrix a)) *
                ((U : CMatrix a) * D * star (U : CMatrix a)) =
                (U : CMatrix a) * star D *
                  (star (U : CMatrix a) *
                    ((U : CMatrix a) * (D * star (U : CMatrix a)))) := by
                  noncomm_ring
            _ = (U : CMatrix a) * star D * (D * star (U : CMatrix a)) := by
                  rw [hcollapse]
            _ = (U : CMatrix a) * (star D * D) * star (U : CMatrix a) := by
                  noncomm_ring
    _ = (U : CMatrix a) *
          Matrix.diagonal (fun i => ((d i ^ (2 * z.re) : ℝ) : ℂ)) *
            star (U : CMatrix a) := by rw [hDpow]
    _ = CFC.rpow A (2 * z.re) := by
          rw [cMatrix_rpow_eq_eigenbasis_diagonal hA.posSemidef (2 * z.re)]

/-- Complex powers sandwich real powers by adding twice the real part of the
complex exponent:
`A^z A^t (A^z)ᴴ = A^(t + 2 Re z)`.

This finite-dimensional identity is the algebraic spine of the strip
interpolation family used for sandwiched Renyi DPI. -/
theorem cMatrixPosDefComplexPower_mul_rpow_mul_star
    {A : CMatrix a} (hA : A.PosDef) (z : ℂ) (t : ℝ) :
    cMatrixPosDefComplexPower A hA z * CFC.rpow A t *
        star (cMatrixPosDefComplexPower A hA z) =
      CFC.rpow A (t + 2 * z.re) := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.posSemidef.isHermitian.eigenvalues
  let Z : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
  let R : CMatrix a := Matrix.diagonal (fun i => ((d i ^ t : ℝ) : ℂ))
  have hdiag :
      Z * R * star Z =
        Matrix.diagonal (fun i => ((d i ^ (t + 2 * z.re) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hpos : 0 < d i := hA.eigenvalues_pos i
      have harg_re : (z * ((Real.log (d i) : ℝ) : ℂ)).re = z.re * Real.log (d i) := by
        simp [Complex.mul_re]
      have hnormSq :
          Complex.normSq (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) =
            d i ^ (2 * z.re) := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, harg_re]
        calc
          (Real.exp (z.re * Real.log (d i))) ^ 2 =
              Real.exp (Real.log (d i) * (2 * z.re)) := by
                rw [sq, ← Real.exp_add]
                congr 1
                ring
          _ = d i ^ (2 * z.re) := by
                rw [Real.rpow_def_of_pos hpos]
      have hstar_mul :
          (starRingEnd ℂ) (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) *
              Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) =
            ((d i ^ (2 * z.re) : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self]
        exact_mod_cast hnormSq
      have hmul :
          Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) *
              ((d i ^ t : ℝ) : ℂ) *
              (starRingEnd ℂ)
                (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) =
            ((d i ^ (t + 2 * z.re) : ℝ) : ℂ) := by
        calc
          Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) *
              ((d i ^ t : ℝ) : ℂ) *
              (starRingEnd ℂ)
                (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) =
              ((d i ^ t : ℝ) : ℂ) *
                (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) *
                  (starRingEnd ℂ)
                    (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))) := by
                ring
          _ = ((d i ^ t : ℝ) : ℂ) * ((d i ^ (2 * z.re) : ℝ) : ℂ) := by
                rw [mul_comm
                  (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
                  ((starRingEnd ℂ)
                    (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))))]
                rw [hstar_mul]
          _ = ((d i ^ t * d i ^ (2 * z.re) : ℝ) : ℂ) := by norm_num
          _ = ((d i ^ (t + 2 * z.re) : ℝ) : ℂ) := by
                rw [Real.rpow_add hpos]
      simpa [Z, R, Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply]
        using hmul
    · have hji : ¬ j = i := fun h => hij h.symm
      simp [Z, R, Matrix.mul_apply, Matrix.diagonal, hij, hji]
  have hUct : Matrix.conjTranspose (U : CMatrix a) = star (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose]
  have hstarUct : Matrix.conjTranspose (star (U : CMatrix a)) = (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
  have hZct : Matrix.conjTranspose Z = star Z := by
    rw [← Matrix.star_eq_conjTranspose]
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  rw [cMatrix_rpow_eq_eigenbasis_diagonal hA.posSemidef t,
    cMatrix_rpow_eq_eigenbasis_diagonal hA.posSemidef (t + 2 * z.re)]
  change ((U : CMatrix a) * Z * star (U : CMatrix a)) *
      ((U : CMatrix a) * R * star (U : CMatrix a)) *
        Matrix.conjTranspose ((U : CMatrix a) * Z * star (U : CMatrix a)) =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((d i ^ (t + 2 * z.re) : ℝ) : ℂ)) *
          star (U : CMatrix a)
  calc
    ((U : CMatrix a) * Z * star (U : CMatrix a)) *
        ((U : CMatrix a) * R * star (U : CMatrix a)) *
          Matrix.conjTranspose ((U : CMatrix a) * Z * star (U : CMatrix a)) =
        (U : CMatrix a) * (Z * R * star Z) * star (U : CMatrix a) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          rw [hstarUct, hZct, hUct]
          calc
            ((U : CMatrix a) * Z * star (U : CMatrix a)) *
                ((U : CMatrix a) * R * star (U : CMatrix a)) *
                  ((U : CMatrix a) * (star Z * star (U : CMatrix a))) =
                ((U : CMatrix a) * Z * (star (U : CMatrix a) * (U : CMatrix a))) *
                  R * (star (U : CMatrix a) * (U : CMatrix a)) *
                    star Z * star (U : CMatrix a) := by
                  noncomm_ring
            _ = (U : CMatrix a) * (Z * R * star Z) * star (U : CMatrix a) := by
                  rw [hUstarU]
                  simp [Matrix.mul_assoc]
    _ = (U : CMatrix a) *
        Matrix.diagonal (fun i => ((d i ^ (t + 2 * z.re) : ℝ) : ℂ)) *
          star (U : CMatrix a) := by rw [hdiag]

/-- On the imaginary axis, positive-definite complex powers are unitary. -/
theorem cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero
    {A : CMatrix a} (hA : A.PosDef) {z : ℂ} (hz : z.re = 0) :
    star (cMatrixPosDefComplexPower A hA z) *
        cMatrixPosDefComplexPower A hA z = 1 := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.posSemidef.isHermitian.eigenvalues
  let D : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
  have hDunit : star D * D = (1 : CMatrix a) := by
    ext i j
    by_cases hij : i = j
    · subst j
      have harg_re : (z * ((Real.log (d i) : ℝ) : ℂ)).re = 0 := by
        simp [Complex.mul_re, hz]
      have hnorm : ‖Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, harg_re, Real.exp_zero]
      have hnormSq :
          Complex.normSq (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm]
        norm_num
      have hstar_mul :
          (starRingEnd ℂ) (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) *
              Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self]
        exact_mod_cast hnormSq
      simpa [D, Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply] using hstar_mul
    · have hji : ¬ j = i := fun h => hij h.symm
      simp [D, Matrix.mul_apply, Matrix.diagonal, hij, hji]
  have hUct : Matrix.conjTranspose (U : CMatrix a) = star (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose]
  have hstarUct : Matrix.conjTranspose (star (U : CMatrix a)) = (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
  have hDct : Matrix.conjTranspose D = star D := by
    rw [← Matrix.star_eq_conjTranspose]
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  change Matrix.conjTranspose ((U : CMatrix a) * D * star (U : CMatrix a)) *
      ((U : CMatrix a) * D * star (U : CMatrix a)) = 1
  calc
    Matrix.conjTranspose ((U : CMatrix a) * D * star (U : CMatrix a)) *
        ((U : CMatrix a) * D * star (U : CMatrix a)) =
        (U : CMatrix a) * (star D * D) * star (U : CMatrix a) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          rw [hstarUct, hDct, hUct]
          have hcollapse :
              star (U : CMatrix a) *
                  ((U : CMatrix a) * (D * star (U : CMatrix a))) =
                D * star (U : CMatrix a) := by
            calc
              star (U : CMatrix a) *
                  ((U : CMatrix a) * (D * star (U : CMatrix a))) =
                  (star (U : CMatrix a) * (U : CMatrix a)) *
                    (D * star (U : CMatrix a)) := by
                    rw [Matrix.mul_assoc]
              _ = 1 * (D * star (U : CMatrix a)) := by rw [hUstarU]
              _ = D * star (U : CMatrix a) := by rw [Matrix.one_mul]
          calc
            (U : CMatrix a) * (star D * star (U : CMatrix a)) *
                ((U : CMatrix a) * D * star (U : CMatrix a)) =
                (U : CMatrix a) * star D *
                  (star (U : CMatrix a) *
                    ((U : CMatrix a) * (D * star (U : CMatrix a)))) := by
                  noncomm_ring
            _ = (U : CMatrix a) * star D * (D * star (U : CMatrix a)) := by
                  rw [hcollapse]
            _ = (U : CMatrix a) * (star D * D) * star (U : CMatrix a) := by
                  noncomm_ring
    _ = (U : CMatrix a) * 1 * star (U : CMatrix a) := by rw [hDunit]
    _ = 1 := by simp

/-- A positive semidefinite matrix with a zero diagonal entry has zero row and
column at that index. -/
theorem PosSemidef.zero_diag_zero_row_col
    {A : CMatrix a} (hA : A.PosSemidef) {i : a} (hii : A i i = 0) (j : a) :
    A i j = 0 ∧ A j i = 0 := by
  classical
  set e : a → ℂ := Pi.single i 1 with he
  have hei : e i = (1 : ℂ) := by
    rw [he, Pi.single_apply, if_pos rfl]
  have hek : ∀ k, k ≠ i → e k = 0 := fun k hk => by
    rw [he, Pi.single_apply, if_neg hk]
  have hmulVec : Matrix.mulVec A e = fun k => A k i := by
    ext k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hei]
    · intro m _ hm
      simp [hek m hm]
    · simp [hei]
  have hform : dotProduct (star e) (Matrix.mulVec A e) = A i i := by
    rw [hmulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hei]
    · intro k _ hk
      simp [hek k hk]
    · simp [hei]
  have hcol : Matrix.mulVec A e = 0 :=
    (hA.dotProduct_mulVec_zero_iff e).mp
      (show dotProduct (star e) (Matrix.mulVec A e) = 0 by rw [hform, hii])
  have hji : A j i = 0 := by
    have h1 : (fun k => A k i) j = 0 := by
      rw [← hmulVec, hcol]
      simp
    exact h1
  refine ⟨?_, hji⟩
  have hherm : star A = A := hA.isHermitian.eq
  have hij : A i j = star (A j i) := by
    rw [show A i j = star A i j from by rw [hherm], Matrix.star_apply A i j]
  rw [hij, hji, star_zero]

omit [Fintype a] [DecidableEq a] in
/-- For a positive semidefinite matrix, a diagonal entry with zero real part is
zero as a complex number. -/
theorem PosSemidef.diag_eq_zero_of_re_eq_zero
    {A : CMatrix a} (hA : A.PosSemidef) {i : a} (hii : (A i i).re = 0) :
    A i i = 0 := by
  have hself : star (A i i) = A i i := by
    have h := congrFun (congrFun hA.isHermitian.eq i) i
    simpa [Matrix.star_apply] using h
  apply Complex.ext
  · simpa using hii
  · have him : -(A i i).im = (A i i).im := by
      simpa using congrArg Complex.im hself
    have him_zero : (A i i).im = 0 := by
      nlinarith [him]
    simpa using him_zero

/-- A PSD matrix whose diagonal entries vanish wherever a nonnegative diagonal
support vanishes is supported by that diagonal matrix. -/
theorem Matrix.Supports.of_posSemidef_diagonal
    {M : CMatrix a} (hM : M.PosSemidef) {d : a → ℝ} (_hd : ∀ i, 0 ≤ d i)
    (hzero : ∀ i, d i = 0 → M i i = 0) :
    Matrix.Supports M
      (Matrix.diagonal fun i => ((d i : ℝ) : ℂ) : CMatrix a) := by
  intro v hv
  ext k
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _hj
  by_cases hdj : d j = 0
  · have hcol : M k j = 0 :=
      (PosSemidef.zero_diag_zero_row_col hM (hzero j hdj) k).2
    simp [hcol]
  · have hdjC : ((d j : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hdj
    have hvj : v j = 0 := by
      have hjv := congrFun hv j
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal, hdjC] using hjv
    simp [hvj]

namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]

/-- A bipartite density matrix is supported on the tensor product of the
supports of its two marginals. This is the finite-dimensional support fact
used to discharge the PSD-domain Petz trace positivity for barred mutual
information. -/
theorem matrix_supports_prod_marginals (ρ : State (Prod a b)) :
    Matrix.Supports ρ.matrix (ρ.marginalA.prod ρ.marginalB).matrix := by
  classical
  let ρA : State a := ρ.marginalA
  let ρB : State b := ρ.marginalB
  let UA : Matrix.unitaryGroup a ℂ := ρA.pos.isHermitian.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ := ρB.pos.isHermitian.eigenvectorUnitary
  let UAB : Matrix.unitaryGroup (Prod a b) ℂ :=
    ⟨Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b),
      kronecker_mem_unitaryGroup UA UB⟩
  let M' : CMatrix (Prod a b) := star (UAB : CMatrix (Prod a b)) * ρ.matrix * UAB
  let dA : a → ℝ := fun i => ρA.pos.isHermitian.eigenvalues i
  let dB : b → ℝ := fun j => ρB.pos.isHermitian.eigenvalues j
  let d : Prod a b → ℝ := fun x => dA x.1 * dB x.2
  have hdA_nonneg : ∀ i, 0 ≤ dA i := by
    intro i
    exact ρA.pos.eigenvalues_nonneg i
  have hdB_nonneg : ∀ j, 0 ≤ dB j := by
    intro j
    exact ρB.pos.eigenvalues_nonneg j
  have hd_nonneg : ∀ x, 0 ≤ d x := by
    intro x
    exact mul_nonneg (hdA_nonneg x.1) (hdB_nonneg x.2)
  have hM'pos : M'.PosSemidef := by
    simpa [M', Matrix.star_eq_conjTranspose] using
      ρ.pos.conjTranspose_mul_mul_same (UAB : CMatrix (Prod a b))
  have hptB :
      partialTraceB (a := a) (b := b) M' =
        Matrix.diagonal fun i => ((dA i : ℝ) : ℂ) := by
    have hloc := partialTraceB_local_unitary_conj (a := a) (b := b) ρ.matrix UA UB
    have hdiag :
        star (UA : CMatrix a) * ρA.matrix * (UA : CMatrix a) =
          Matrix.diagonal fun i => ((dA i : ℝ) : ℂ) := by
      have hspec := ρA.pos.isHermitian.spectral_theorem
      -- 4.34: `spectral_theorem` now states the diagonal with
      -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
      -- pointwise coercion used below.
      rw [show (RCLike.ofReal ∘ ρA.pos.isHermitian.eigenvalues) =
            (fun i => ((ρA.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
      -- The spectral theorem is `ρA = UA * D * UAᴴ`; conjugating by `UAᴴ`
      -- gives the diagonal eigenvalue matrix.
      have hρA :
          ρA.matrix =
            (UA : CMatrix a) * (Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)) *
              star (UA : CMatrix a) := by
        simpa [UA, dA, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
          using hspec
      calc
        star (UA : CMatrix a) * ρA.matrix * (UA : CMatrix a)
            = star (UA : CMatrix a) *
                ((UA : CMatrix a) * (Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)) *
                  star (UA : CMatrix a)) * (UA : CMatrix a) := by
                rw [hρA]
        _ = (star (UA : CMatrix a) * (UA : CMatrix a)) *
              (Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)) *
                (star (UA : CMatrix a) * (UA : CMatrix a)) := by
                noncomm_ring
        _ = Matrix.diagonal fun i => ((dA i : ℝ) : ℂ) := by
                rw [Unitary.coe_star_mul_self]
                simp
    simpa [M', UAB, ρA, State.marginalA_matrix] using hloc.trans hdiag
  have hptA :
      partialTraceA (a := a) (b := b) M' =
        Matrix.diagonal fun j => ((dB j : ℝ) : ℂ) := by
    have hloc := partialTraceA_local_unitary_conj (a := a) (b := b) ρ.matrix UA UB
    have hdiag :
        star (UB : CMatrix b) * ρB.matrix * (UB : CMatrix b) =
          Matrix.diagonal fun j => ((dB j : ℝ) : ℂ) := by
      have hspec := ρB.pos.isHermitian.spectral_theorem
      -- 4.34: `spectral_theorem` now states the diagonal with
      -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
      -- pointwise coercion used below.
      rw [show (RCLike.ofReal ∘ ρB.pos.isHermitian.eigenvalues) =
            (fun i => ((ρB.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
      have hρB :
          ρB.matrix =
            (UB : CMatrix b) * (Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)) *
              star (UB : CMatrix b) := by
        simpa [UB, dB, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
          using hspec
      calc
        star (UB : CMatrix b) * ρB.matrix * (UB : CMatrix b)
            = star (UB : CMatrix b) *
                ((UB : CMatrix b) * (Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)) *
                  star (UB : CMatrix b)) * (UB : CMatrix b) := by
                rw [hρB]
        _ = (star (UB : CMatrix b) * (UB : CMatrix b)) *
              (Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)) *
                (star (UB : CMatrix b) * (UB : CMatrix b)) := by
                noncomm_ring
        _ = Matrix.diagonal fun j => ((dB j : ℝ) : ℂ) := by
                rw [Unitary.coe_star_mul_self]
                simp
    simpa [M', UAB, ρB, State.marginalB_matrix] using hloc.trans hdiag
  have hzero : ∀ x : Prod a b, d x = 0 → M' x x = 0 := by
    intro x hdx
    rcases x with ⟨i, j⟩
    have hcases : dA i = 0 ∨ dB j = 0 := by
      exact mul_eq_zero.mp hdx
    have hdiag_re_zero : (M' (i, j) (i, j)).re = 0 := by
      rcases hcases with hAi | hBj
      · have hsum_complex := congrFun (congrFun hptB i) i
        have hsum_re := congrArg Complex.re hsum_complex
        have hsum_zero : (∑ k : b, (M' (i, k) (i, k)).re) = 0 := by
          simpa [partialTraceB, Matrix.diagonal, dA, hAi] using hsum_re
        have hnonneg : ∀ k ∈ (Finset.univ : Finset b), 0 ≤ (M' (i, k) (i, k)).re := by
          intro k _
          exact posSemidef_diagonal_re_nonneg hM'pos (i, k)
        have hle :
            (M' (i, j) (i, j)).re ≤
              ∑ k : b, (M' (i, k) (i, k)).re :=
          Finset.single_le_sum hnonneg (Finset.mem_univ j)
        exact le_antisymm (by simpa [hsum_zero] using hle)
          (posSemidef_diagonal_re_nonneg hM'pos (i, j))
      · have hsum_complex := congrFun (congrFun hptA j) j
        have hsum_re := congrArg Complex.re hsum_complex
        have hsum_zero : (∑ k : a, (M' (k, j) (k, j)).re) = 0 := by
          simpa [partialTraceA, Matrix.diagonal, dB, hBj] using hsum_re
        have hnonneg : ∀ k ∈ (Finset.univ : Finset a), 0 ≤ (M' (k, j) (k, j)).re := by
          intro k _
          exact posSemidef_diagonal_re_nonneg hM'pos (k, j)
        have hle :
            (M' (i, j) (i, j)).re ≤
              ∑ k : a, (M' (k, j) (k, j)).re :=
          Finset.single_le_sum hnonneg (Finset.mem_univ i)
        exact le_antisymm (by simpa [hsum_zero] using hle)
          (posSemidef_diagonal_re_nonneg hM'pos (i, j))
    exact PosSemidef.diag_eq_zero_of_re_eq_zero hM'pos hdiag_re_zero
  have hdiagSupport :
      Matrix.Supports M'
        (Matrix.diagonal fun x : Prod a b => ((d x : ℝ) : ℂ) : CMatrix (Prod a b)) :=
    Matrix.Supports.of_posSemidef_diagonal hM'pos hd_nonneg hzero
  have hconj := Matrix.Supports.unitary_conj hdiagSupport UAB
  have hMback :
      (UAB : CMatrix (Prod a b)) * M' * star (UAB : CMatrix (Prod a b)) =
        ρ.matrix := by
    have hUU : (UAB : CMatrix (Prod a b)) * star (UAB : CMatrix (Prod a b)) = 1 := by
      exact Unitary.coe_mul_star_self UAB
    change (UAB : CMatrix (Prod a b)) *
        (star (UAB : CMatrix (Prod a b)) * ρ.matrix * (UAB : CMatrix (Prod a b))) *
          star (UAB : CMatrix (Prod a b)) = ρ.matrix
    calc
      (UAB : CMatrix (Prod a b)) *
          (star (UAB : CMatrix (Prod a b)) * ρ.matrix * (UAB : CMatrix (Prod a b))) *
            star (UAB : CMatrix (Prod a b))
          =
            ((UAB : CMatrix (Prod a b)) * star (UAB : CMatrix (Prod a b))) *
              ρ.matrix *
                ((UAB : CMatrix (Prod a b)) * star (UAB : CMatrix (Prod a b))) := by
              noncomm_ring
      _ = ρ.matrix := by
              rw [hUU]
              simp
  have hNback :
      (UAB : CMatrix (Prod a b)) *
          (Matrix.diagonal fun x : Prod a b => ((d x : ℝ) : ℂ)) *
          star (UAB : CMatrix (Prod a b)) =
        (ρA.prod ρB).matrix := by
    have hA :
        ρA.matrix =
          (UA : CMatrix a) * (Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)) *
            star (UA : CMatrix a) := by
      have hspec := ρA.pos.isHermitian.spectral_theorem
      -- 4.34: `spectral_theorem` now states the diagonal with
      -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
      -- pointwise coercion used here.
      rw [show (RCLike.ofReal ∘ ρA.pos.isHermitian.eigenvalues) =
            (fun i => ((ρA.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
      simpa [UA, dA, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
        using hspec
    have hB :
        ρB.matrix =
          (UB : CMatrix b) * (Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)) *
            star (UB : CMatrix b) := by
      have hspec := ρB.pos.isHermitian.spectral_theorem
      -- 4.34: `spectral_theorem` now states the diagonal with
      -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
      -- pointwise coercion used here.
      rw [show (RCLike.ofReal ∘ ρB.pos.isHermitian.eigenvalues) =
            (fun i => ((ρB.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
      simpa [UB, dB, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
        using hspec
    let DA : CMatrix a := Matrix.diagonal fun i => ((dA i : ℝ) : ℂ)
    let DB : CMatrix b := Matrix.diagonal fun j => ((dB j : ℝ) : ℂ)
    have hD :
        (Matrix.diagonal fun x : Prod a b => ((d x : ℝ) : ℂ) : CMatrix (Prod a b)) =
          Matrix.kronecker DA DB := by
      ext x y
      by_cases hxy : x = y
      · subst y
        simp [DA, DB, d, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.diagonal]
      · have hneq : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
          by_cases h1 : x.1 = y.1
          · right
            intro h2
            exact hxy (Prod.ext h1 h2)
          · left
            exact h1
        rcases hneq with hneqA | hneqB
        · simp [DA, DB, d, Matrix.kronecker, Matrix.kroneckerMap_apply,
            Matrix.diagonal, hxy, hneqA]
        · simp [DA, DB, d, Matrix.kronecker, Matrix.kroneckerMap_apply,
            Matrix.diagonal, hxy, hneqB]
    have hUAB :
        (UAB : CMatrix (Prod a b)) =
          Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b) := rfl
    have hstarUAB :
        star (UAB : CMatrix (Prod a b)) =
          Matrix.kronecker (star (UA : CMatrix a)) (star (UB : CMatrix b)) := by
      simpa [UAB, Matrix.star_eq_conjTranspose] using
        Matrix.conjTranspose_kronecker (UA : CMatrix a) (UB : CMatrix b)
    change (UAB : CMatrix (Prod a b)) *
          (Matrix.diagonal fun x : Prod a b => ((d x : ℝ) : ℂ)) *
          star (UAB : CMatrix (Prod a b)) =
        Matrix.kronecker ρA.matrix ρB.matrix
    rw [hD, hUAB, hstarUAB]
    change (Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b) *
          Matrix.kronecker DA DB) *
          Matrix.kronecker (star (UA : CMatrix a)) (star (UB : CMatrix b)) =
        Matrix.kronecker ρA.matrix ρB.matrix
    rw [hA, hB]
    simp [DA, DB, Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  simpa [hMback, hNback, ρA, ρB] using hconj

end State

/-- Unitary conjugation preserves positive semidefiniteness. -/
theorem posSemidef_unitary_conj {A : CMatrix a} (hA : A.PosSemidef)
    (U : Matrix.unitaryGroup a ℂ) :
    (star (U : CMatrix a) * A * (U : CMatrix a)).PosSemidef := by
  -- 4.34: the PosSemidef conjTranspose lemmas now state results with `ᴴ`;
  -- `Matrix.star_eq_conjTranspose` normalizes the goal's `star` to match.
  simpa [Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using
    hA.conjTranspose_mul_mul_same (U : CMatrix a)

/-- Real powers commute with inverse unitary conjugation on PSD matrices. -/
theorem cMatrix_rpow_unitary_conj {A : CMatrix a} (hA : A.PosSemidef)
    (U : Matrix.unitaryGroup a ℂ) {s : ℝ} (hs0 : 0 ≤ s) :
    CFC.rpow (star (U : CMatrix a) * A * (U : CMatrix a)) s =
      star (U : CMatrix a) * CFC.rpow A s * (U : CMatrix a) := by
  change (star (U : CMatrix a) * A * (U : CMatrix a)) ^ s =
    star (U : CMatrix a) * (A ^ s) * (U : CMatrix a)
  have hmap_nonneg : 0 ≤ star (U : CMatrix a) * A * (U : CMatrix a) :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_unitary_conj hA U)
  have hA_nonneg : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  rw [CFC.rpow_eq_cfc_real (a := star (U : CMatrix a) * A * (U : CMatrix a))
    (y := s) hmap_nonneg]
  rw [CFC.rpow_eq_cfc_real (a := A) (y := s) hA_nonneg]
  simpa [Unitary.conjStarAlgAut_symm_apply] using
    (StarAlgHomClass.map_cfc
      ((Unitary.conjStarAlgAut ℂ (CMatrix a) U).symm)
      (fun x : ℝ => x ^ s) A
      (hf := (Real.continuous_rpow_const hs0).continuousOn)
      (hφ := by
        change Continuous fun A : CMatrix a => star (U : CMatrix a) * A * (U : CMatrix a)
        fun_prop)).symm

/-- Real powers commute with forward unitary conjugation on PSD matrices for
nonnegative exponents. -/
theorem cMatrix_rpow_conjStarAlgAut_nonneg
    (U : Matrix.unitaryGroup a ℂ) {A : CMatrix a} (hA : A.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) :
    CFC.rpow (Unitary.conjStarAlgAut ℂ _ U A) s =
      Unitary.conjStarAlgAut ℂ _ U (CFC.rpow A s) := by
  change (Unitary.conjStarAlgAut ℂ _ U A) ^ s =
    Unitary.conjStarAlgAut ℂ _ U (A ^ s)
  have hmap_nonneg : 0 ≤ Unitary.conjStarAlgAut ℂ (CMatrix a) U A := by
    rw [Unitary.conjStarAlgAut_apply]
    exact Matrix.nonneg_iff_posSemidef.mpr
      (hA.mul_mul_conjTranspose_same (U : CMatrix a))
  have hA_nonneg : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  rw [CFC.rpow_eq_cfc_real (a := Unitary.conjStarAlgAut ℂ (CMatrix a) U A)
    (y := s) hmap_nonneg]
  rw [CFC.rpow_eq_cfc_real (a := A) (y := s) hA_nonneg]
  simpa using
    (StarAlgHomClass.map_cfc
      (Unitary.conjStarAlgAut ℂ (CMatrix a) U)
      (fun x : ℝ => x ^ s) A
      (hf := (Real.continuous_rpow_const hs0).continuousOn)
      (hφ := by
        change Continuous fun A : CMatrix a => (U : CMatrix a) * A * star (U : CMatrix a)
        fun_prop)).symm

private theorem cMatrix_rpow_kronecker_nonneg_core
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {A : CMatrix a} {B : CMatrix b} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) :
    CFC.rpow (Matrix.kronecker A B) s =
      Matrix.kronecker (CFC.rpow A s) (CFC.rpow B s) := by
  let UA := hA.isHermitian.eigenvectorUnitary
  let UB := hB.isHermitian.eigenvectorUnitary
  let U : Matrix.unitaryGroup (Prod a b) ℂ :=
    ⟨Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b),
      Matrix.kronecker_mem_unitary UA.2 UB.2⟩
  let da : a -> ℝ := hA.isHermitian.eigenvalues
  let db : b -> ℝ := hB.isHermitian.eigenvalues
  let dprod : Prod a b -> ℝ := fun i => da i.1 * db i.2
  have hda : ∀ i, 0 ≤ da i := fun i => hA.eigenvalues_nonneg i
  have hdb : ∀ i, 0 ≤ db i := fun i => hB.eigenvalues_nonneg i
  have hdprod : ∀ i, 0 ≤ dprod i := fun i => mul_nonneg (hda i.1) (hdb i.2)
  have hA_spec :
      A = Unitary.conjStarAlgAut ℂ _ UA
        (Matrix.diagonal (fun i => (da i : ℂ))) := by
    simpa [UA, da, Function.comp_def] using hA.isHermitian.spectral_theorem
  have hB_spec :
      B = Unitary.conjStarAlgAut ℂ _ UB
        (Matrix.diagonal (fun i => (db i : ℂ))) := by
    simpa [UB, db, Function.comp_def] using hB.isHermitian.spectral_theorem
  have hAB_spec :
      Matrix.kronecker A B =
        Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal (fun i => (dprod i : ℂ))) := by
    rw [hA_spec, hB_spec]
    simp [U, dprod, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal, Matrix.mul_assoc]
  have hDprod_psd :
      (Matrix.diagonal (fun i => (dprod i : ℂ)) : CMatrix (Prod a b)).PosSemidef :=
    Matrix.PosSemidef.diagonal (d := fun i => (dprod i : ℂ)) (by
      intro i
      change (0 : ℂ) ≤ (dprod i : ℂ)
      exact_mod_cast hdprod i)
  have hA_rpow :
      CFC.rpow A s =
        Unitary.conjStarAlgAut ℂ _ UA
          (Matrix.diagonal (fun i => ((da i ^ s : ℝ) : ℂ))) := by
    rw [hA_spec]
    rw [cMatrix_rpow_conjStarAlgAut_nonneg UA
      (Matrix.PosSemidef.diagonal (d := fun i => (da i : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ (da i : ℂ)
        exact_mod_cast hda i)) hs0]
    rw [cMatrix_rpow_diagonal_ofReal da hda s]
  have hB_rpow :
      CFC.rpow B s =
        Unitary.conjStarAlgAut ℂ _ UB
          (Matrix.diagonal (fun i => ((db i ^ s : ℝ) : ℂ))) := by
    rw [hB_spec]
    rw [cMatrix_rpow_conjStarAlgAut_nonneg UB
      (Matrix.PosSemidef.diagonal (d := fun i => (db i : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ (db i : ℂ)
        exact_mod_cast hdb i)) hs0]
    rw [cMatrix_rpow_diagonal_ofReal db hdb s]
  have hleft :
      CFC.rpow (Matrix.kronecker A B) s =
        Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal (fun i => ((dprod i ^ s : ℝ) : ℂ))) := by
    rw [hAB_spec]
    rw [cMatrix_rpow_conjStarAlgAut_nonneg U hDprod_psd hs0]
    rw [cMatrix_rpow_diagonal_ofReal dprod hdprod s]
  have hdiag :
      Matrix.diagonal (fun i : Prod a b => ((dprod i ^ s : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Prod a b =>
          (((da i.1 ^ s) * (db i.2 ^ s) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [dprod, Real.mul_rpow (hda i.1) (hdb i.2)]
    · simp [Matrix.diagonal, hij]
  have hright :
      Matrix.kronecker (CFC.rpow A s) (CFC.rpow B s) =
        Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal (fun i : Prod a b =>
            (((da i.1 ^ s) * (db i.2 ^ s) : ℝ) : ℂ))) := by
    rw [hA_rpow, hB_rpow]
    simp [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal, Matrix.mul_assoc]
  rw [hleft, hdiag, hright]

/-- Kronecker products commute with `CFC.rpow` for positive semidefinite
matrices and nonnegative exponents. -/
theorem cMatrix_rpow_kronecker_nonneg
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {A : CMatrix a} {B : CMatrix b} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) :
    CFC.rpow (Matrix.kronecker A B) s =
      Matrix.kronecker (CFC.rpow A s) (CFC.rpow B s) :=
  cMatrix_rpow_kronecker_nonneg_core hA hB hs0

/-- The `p`-power trace of a positive semidefinite matrix, `Tr A^p`, as a real
number.  The PSD hypothesis is a parameter so downstream theorem statements
carry their domain explicitly. -/
def psdTracePower (A : CMatrix a) (_hA : A.PosSemidef) (p : ℝ) : ℝ :=
  (CFC.rpow A p).trace.re

/-- PSD power traces unfold to the sum of eigenvalue powers. -/
theorem psdTracePower_eq_sum_eigenvalues_rpow
    (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) :
    psdTracePower A hA p = ∑ i, hA.isHermitian.eigenvalues i ^ p := by
  rw [psdTracePower]
  change (Matrix.trace (A ^ p)).re = ∑ i, hA.isHermitian.eigenvalues i ^ p
  rw [CFC.rpow_eq_cfc_real (a := A) (y := p)
    (ha := Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hA.isHermitian.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Function.comp_apply]

/-- PSD power traces are invariant under rectangular isometry conjugation.

For `Vᴴ V = I`, the matrix `V A Vᴴ` has the same nonzero spectrum as `A`,
with only additional zero eigenvalues. Positive powers kill the additional
zero roots, so the `Tr(A^p)` expression is unchanged for `p > 0`. -/
theorem psdTracePower_isometry_conj
    {r : Type v} [Fintype r] [DecidableEq r]
    (V : Matrix r a ℂ) {A : CMatrix a} (hA : A.PosSemidef)
    (hV : Matrix.conjTranspose V * V = (1 : CMatrix a))
    {p : ℝ} (hp : 0 < p) :
    psdTracePower (V * A * Matrix.conjTranspose V)
        (hA.mul_mul_conjTranspose_same V) p =
      psdTracePower A hA p := by
  rw [psdTracePower_eq_sum_eigenvalues_rpow,
    psdTracePower_eq_sum_eigenvalues_rpow]
  have hpoly := Matrix.charpoly_isometry_conj (V := V) A hV
  have hP : (V * A * Matrix.conjTranspose V).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hQ : A.charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hroot :=
    Matrix.roots_re_rpow_sum_eq_of_X_pow_mul_eq (p := p) hp hP hQ hpoly
  have hVA := hA.mul_mul_conjTranspose_same V
  have hrootsVA := hVA.isHermitian.roots_charpoly_eq_eigenvalues
  have hrootsA := hA.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hrootsVA, hrootsA] at hroot
  simpa using hroot

end
end QIT
end


