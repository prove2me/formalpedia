-- Prove2me | Definitions.hex_89.hex_f2.Def_ECQit03
-- name    : ECQit03
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:17:31.386953+00:00
-- url     : https://prove2.me/theorems/89f25bc0-7d16-5e9c-bbfc-bdaf37fe7967
-- title:
--   Schatten estimates for positive matrices
-- statement:
--   A positive matrix $A$ has trace power $\mathrm{Tr}(A^p)$ given by the sum of the $p$th powers of its eigenvalues. Continuity of positive powers, compression to the support and trace inequalities for conjugate exponents allow these formulas to be applied to singular matrices.
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean

import Definitions.hex_90.hex_51.Def_ECQit02b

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

section RpowContinuity

open scoped Matrix.Norms.L2Operator

local instance cMatrixNonUnitalCStarAlgebraForSchattenContinuity
    (n : Type*) [Fintype n] [DecidableEq n] :
    NonUnitalCStarAlgebra (Matrix n n ℂ) := ⟨⟩

local instance cMatrixCStarAlgebraForSchattenContinuity
    (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) := ⟨⟩

/-- Real positive matrix powers are continuous along PSD-constrained
convergent filters.  This is the finite-dimensional CFC continuity step needed
to pass from positive-definite regularizations back to PSD witnesses. -/
theorem cMatrix_rpow_tendsto_of_tendsto_posSemidef
    {X : Type*} {l : Filter X} {F : X → CMatrix a} {A : CMatrix a}
    {p : ℝ} (hp : 0 < p)
    (hF : Filter.Tendsto F l (nhds A))
    (hFpsd : ∀ᶠ x in l, (F x).PosSemidef)
    (hA : A.PosSemidef) :
    Filter.Tendsto (fun x => CFC.rpow (F x) p) l
      (nhds (CFC.rpow A p)) := by
  let f : ℝ≥0 → ℝ≥0 := fun x => x ^ p
  have hcontOn :
      ContinuousOn (fun A : CMatrix a => cfc f A)
        {A : CMatrix a | 0 ≤ A} := by
    exact ContinuousOn.cfc_nnreal_of_mem_nhdsSet
      (A := CMatrix a) (s := Set.univ) (f := f)
      (by simp)
      continuousOn_id
      (by intro x hx; exact hx)
      (by simpa [f] using
        (NNReal.continuousOn_rpow_const (s := Set.univ) (.inr hp.le)))
  have hcont := hcontOn.continuousWithinAt
    (by simpa using (Matrix.nonneg_iff_posSemidef.mpr hA))
  have hwithin : Filter.Tendsto F l
      (nhdsWithin A {A : CMatrix a | 0 ≤ A}) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hF, hFpsd.mono fun x hx => by
      simpa using (Matrix.nonneg_iff_posSemidef.mpr hx)⟩
  have hnn : Filter.Tendsto (fun x => cfc f (F x)) l (nhds (cfc f A)) :=
    hcont.tendsto.comp hwithin
  have hsource : cfc f A = CFC.rpow A p := by
    simp [f, CFC.rpow_def]
  have hevent : (fun x => cfc f (F x)) =ᶠ[l]
      (fun x => CFC.rpow (F x) p) := by
    filter_upwards [hFpsd] with x hx
    simp [f, CFC.rpow_def]
  rw [← hsource]
  exact hnn.congr' hevent

/-- The real trace of a positive matrix power is continuous along
PSD-constrained convergent filters. -/
theorem cMatrix_rpow_trace_re_tendsto_of_tendsto_posSemidef
    {X : Type*} {l : Filter X} {F : X → CMatrix a} {A : CMatrix a}
    {p : ℝ} (hp : 0 < p)
    (hF : Filter.Tendsto F l (nhds A))
    (hFpsd : ∀ᶠ x in l, (F x).PosSemidef)
    (hA : A.PosSemidef) :
    Filter.Tendsto (fun x => ((CFC.rpow (F x) p).trace).re) l
      (nhds ((CFC.rpow A p).trace.re)) := by
  have hpow := cMatrix_rpow_tendsto_of_tendsto_posSemidef hp hF hFpsd hA
  have htraceCont : Continuous fun M : CMatrix a => M.trace :=
    Continuous.matrix_trace continuous_id
  exact (Complex.continuous_re.tendsto _).comp (htraceCont.tendsto _ |>.comp hpow)

omit [Fintype a] in
/-- Adding a nonnegative scalar multiple of the identity preserves positive
semidefiniteness. -/
theorem cMatrix_posSemidef_add_nonneg_smul_one_posSemidef
    {A : CMatrix a} (hA : A.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    (A + ε • (1 : CMatrix a)).PosSemidef :=
  Matrix.PosSemidef.add hA (Matrix.PosSemidef.smul Matrix.PosSemidef.one hε)

/-- Right-regularizing a PSD matrix by `ε I` preserves the positive-power trace
in the limit `ε → 0+`. -/
theorem cMatrix_rpow_trace_re_tendsto_add_pos_smul_one
    {A : CMatrix a} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto
      (fun ε : ℝ => ((CFC.rpow (A + ε • (1 : CMatrix a)) p).trace).re)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((CFC.rpow A p).trace.re)) := by
  have hpath : Filter.Tendsto (fun ε : ℝ => A + ε • (1 : CMatrix a))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds A) := by
    have hcont : Continuous fun ε : ℝ => A + ε • (1 : CMatrix a) := by
      fun_prop
    simpa using (hcont.continuousWithinAt (x := (0 : ℝ))
      (s := Set.Ioi (0 : ℝ))).tendsto
  have hpsd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (A + ε • (1 : CMatrix a)).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact cMatrix_posSemidef_add_nonneg_smul_one_posSemidef hA hε.le
  exact cMatrix_rpow_trace_re_tendsto_of_tendsto_posSemidef hp hpath hpsd hA

omit [Fintype a] in
/-- The right-regularization path `A + ε I` tends to `A` as `ε → 0+`. -/
theorem cMatrix_tendsto_add_pos_smul_one
    {A : CMatrix a} :
    Filter.Tendsto (fun ε : ℝ => A + ε • (1 : CMatrix a))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds A) := by
  have hcont : Continuous fun ε : ℝ => A + ε • (1 : CMatrix a) := by
    fun_prop
  simpa using (hcont.continuousWithinAt (x := (0 : ℝ))
    (s := Set.Ioi (0 : ℝ))).tendsto

/-- If `B` is already on the PSD `q`-unit sphere, then normalizing the
positive-definite regularization `B + δ I` converges back to `B`. -/
theorem cMatrix_normalized_regularized_tendsto_of_psdTracePower_eq_one
    {B : CMatrix a} (hB : B.PosSemidef) {q : ℝ} (hq : 0 < q)
    (hBq : psdTracePower B hB q = 1) :
    Filter.Tendsto
      (fun δ : ℝ =>
        let Bδ : CMatrix a := B + δ • (1 : CMatrix a)
        let scale : ℝ := ((CFC.rpow Bδ q).trace.re) ^ (-(1 / q))
        scale • Bδ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds B) := by
  have htrace := cMatrix_rpow_trace_re_tendsto_add_pos_smul_one hB hq
  have hscale : Filter.Tendsto
      (fun δ : ℝ => ((CFC.rpow (B + δ • (1 : CMatrix a)) q).trace.re) ^
        (-(1 / q)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ (-(1 / q))) (1 : ℝ) :=
      Real.continuousAt_rpow_const 1 (-(1 / q)) (Or.inl one_ne_zero)
    have htrace_one : Filter.Tendsto
        (fun ε : ℝ => (trace (CFC.rpow (B + ε • (1 : CMatrix a)) q)).re)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ)) := by
      have hBq' : (trace (B ^ q)).re = (1 : ℝ) := by
        simpa [psdTracePower] using hBq
      simpa [hBq'] using htrace
    -- 4.34: `Function.comp` no longer collapses in the default simp set.
    simpa [Function.comp_def] using hcont.tendsto.comp htrace_one
  have hpath := cMatrix_tendsto_add_pos_smul_one (A := B)
  simpa using hscale.smul hpath

end RpowContinuity

/-- Real powers commute with nonnegative real scalar multiplication of a PSD
matrix. -/
theorem cMatrix_rpow_real_smul_posSemidef_schatten
    {A : CMatrix a} (hA : A.PosSemidef) {lambda s : ℝ} (hlambda : 0 ≤ lambda) :
    CFC.rpow (lambda • A : CMatrix a) s =
      (lambda ^ s : ℝ) • CFC.rpow A s := by
  let U : Matrix.unitaryGroup a ℂ := hA.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.isHermitian.eigenvalues
  have hd : ∀ i, 0 ≤ d i := fun i => hA.eigenvalues_nonneg i
  have hA_spec :
      A = (U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a) := by
    have hspec := hA.isHermitian.spectral_theorem
    -- 4.34: `spectral_theorem` now states the diagonal with
    -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
    -- pointwise coercion used here.
    rw [show (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) =
          (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
    simpa [U, d, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hspec
  have hscaled_spec :
      (lambda • A : CMatrix a) =
        (U : CMatrix a) *
          (Matrix.diagonal fun i => ((lambda * d i : ℝ) : ℂ)) *
            star (U : CMatrix a) := by
    rw [hA_spec]
    have hdiag :
        (lambda • (Matrix.diagonal fun i => (d i : ℂ)) : CMatrix a) =
          Matrix.diagonal fun i => ((lambda * d i : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.smul_apply]
      · simp [Matrix.smul_apply, Matrix.diagonal, hij]
    calc
      (lambda • (((U : CMatrix a) *
          (Matrix.diagonal fun i => (d i : ℂ))) * star (U : CMatrix a)) :
          CMatrix a)
          = (lambda • ((U : CMatrix a) *
              (Matrix.diagonal fun i => (d i : ℂ))) : CMatrix a) *
                star (U : CMatrix a) := by
              rw [Matrix.smul_mul]
      _ = ((U : CMatrix a) *
              (lambda • (Matrix.diagonal fun i => (d i : ℂ)) : CMatrix a)) *
                star (U : CMatrix a) := by
              rw [Matrix.mul_smul]
      _ = (U : CMatrix a) *
          (Matrix.diagonal fun i => ((lambda * d i : ℝ) : ℂ)) *
            star (U : CMatrix a) := by
              rw [hdiag]
  have hscaled_nonneg : ∀ i, 0 ≤ lambda * d i := fun i =>
    mul_nonneg hlambda (hd i)
  rw [hscaled_spec]
  rw [cMatrix_rpow_unitary_conj_diagonal_ofReal U (fun i => lambda * d i)
    hscaled_nonneg s]
  rw [cMatrix_rpow_eq_eigenbasis_diagonal hA s]
  have hdiag_pow :
      Matrix.diagonal (fun i => (((lambda * d i) ^ s : ℝ) : ℂ)) =
        ((lambda ^ s : ℝ) •
          Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) : CMatrix a) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.smul_apply, Real.mul_rpow hlambda (hd _)]
    · simp [Matrix.smul_apply, Matrix.diagonal, hij]
  rw [hdiag_pow]
  calc
    (U : CMatrix a) *
          (((lambda ^ s : ℝ) •
            Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) : CMatrix a)) *
        star (U : CMatrix a)
        = ((lambda ^ s : ℝ) •
            ((U : CMatrix a) *
              Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ))) : CMatrix a) *
            star (U : CMatrix a) := by
          rw [Matrix.mul_smul]
    _ = ((lambda ^ s : ℝ) •
          (((U : CMatrix a) *
            Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ))) *
              star (U : CMatrix a)) : CMatrix a) := by
          rw [Matrix.smul_mul]

/-- PSD power traces are homogeneous under nonnegative real scalar
multiplication. -/
theorem psdTracePower_real_smul_posSemidef
    {A : CMatrix a} (hA : A.PosSemidef) {lambda p : ℝ} (hlambda : 0 ≤ lambda) :
    psdTracePower (lambda • A : CMatrix a) (Matrix.PosSemidef.smul hA hlambda) p =
      lambda ^ p * psdTracePower A hA p := by
  rw [psdTracePower, cMatrix_rpow_real_smul_posSemidef_schatten hA hlambda,
    Matrix.trace_smul]
  simp [psdTracePower]

/-- PSD power traces are invariant under unitary conjugation. -/
theorem psdTracePower_unitary_conj
    (U : Matrix.unitaryGroup a ℂ) {A : CMatrix a} (hA : A.PosSemidef)
    {p : ℝ} (hp : 0 ≤ p) :
    psdTracePower (star (U : CMatrix a) * A * (U : CMatrix a))
      (posSemidef_unitary_conj hA U) p =
      psdTracePower A hA p := by
  rw [psdTracePower, psdTracePower, cMatrix_rpow_unitary_conj hA U hp]
  rw [Matrix.trace_mul_cycle]
  simp

/-- PSD power traces of nonnegative real diagonal matrices are entrywise
power sums. -/
theorem psdTracePower_diagonal_ofReal
    (d : a → ℝ) (hd : ∀ i, 0 ≤ d i) (p : ℝ) :
    psdTracePower (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a)
      (Matrix.PosSemidef.diagonal (d := fun i => (d i : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ (d i : ℂ)
        exact_mod_cast hd i)) p =
      ∑ i, d i ^ p := by
  rw [psdTracePower, cMatrix_rpow_diagonal_ofReal d hd p, Matrix.trace_diagonal]
  simp

/-- Kernel support domination forces zero diagonal entries of the supported
matrix in zero-eigenvalue directions of the supporting PSD matrix. -/
theorem supports_conjugate_diagonal_re_eq_zero
    {M N : CMatrix a} (hN : N.PosSemidef) (hSupport : Matrix.Supports M N)
    {i : a} (hi : hN.isHermitian.eigenvalues i = 0) :
    ((star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
      (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i i).re = 0 := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let v : a → ℂ := ⇑(hN.isHermitian.eigenvectorBasis i)
  have hNv : N.mulVec v = 0 := by
    have h := hN.isHermitian.mulVec_eigenvectorBasis i
    rw [hi] at h
    simpa [v] using h
  have hMv : M.mulVec v = 0 := hSupport v hNv
  have hMU : ∀ k, (M * (U : CMatrix a)) k i = 0 := by
    intro k
    have hk := congrFun hMv k
    simpa [v, U, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using hk
  have hentry :
      (star (U : CMatrix a) * M * (U : CMatrix a)) i i = 0 := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, hMU]
  simpa [U] using congrArg Complex.re hentry

/-- Kernel support domination kills the entire zero-eigenvalue column of the
supported matrix in the supporting PSD matrix's spectral basis.  This
right-support version does not require the supported matrix itself to be PSD. -/
theorem supports_conjugate_entry_eq_zero_of_right_zero
    {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N)
    {i j : a} (hj : hN.isHermitian.eigenvalues j = 0) :
    (star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
      (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i j = 0 := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let v : a → ℂ := ⇑(hN.isHermitian.eigenvectorBasis j)
  have hNv : N.mulVec v = 0 := by
    have h := hN.isHermitian.mulVec_eigenvectorBasis j
    rw [hj] at h
    simpa [v] using h
  have hMv : M.mulVec v = 0 := hSupport v hNv
  have hMU : ∀ k, (M * (U : CMatrix a)) k j = 0 := by
    intro k
    have hk := congrFun hMv k
    simpa [v, U, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using hk
  calc
    (star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
        (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i j =
        (star (U : CMatrix a) * (M * (U : CMatrix a))) i j := by
          simp [U, Matrix.mul_assoc]
    _ = ∑ k, (star (U : CMatrix a)) i k * (M * (U : CMatrix a)) k j := by
          simp [Matrix.mul_apply]
    _ = 0 := by
          simp [hMU]

/-- Kernel support domination plus PSD of the supported matrix kills the
entire row and column in zero-eigenvalue directions of the supporting matrix's
spectral basis. -/
theorem supports_conjugate_entry_eq_zero_of_left_or_right_zero
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N)
    {i j : a}
    (hzero : hN.isHermitian.eigenvalues i = 0 ∨
      hN.isHermitian.eigenvalues j = 0) :
    (star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
      (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i j = 0 := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let M' : CMatrix a := star (U : CMatrix a) * M * (U : CMatrix a)
  have hM' : M'.PosSemidef := by
    simpa [M'] using posSemidef_unitary_conj hM U
  rcases hzero with hi | hj
  · have hdiag :
        (M' i i).re = 0 := by
      simpa [M', U] using
        supports_conjugate_diagonal_re_eq_zero (M := M) (N := N) hN hSupport
          (i := i) hi
    exact (posSemidef_zero_diag_re_zero_row_col hM' hdiag j).1
  · have hdiag :
        (M' j j).re = 0 := by
      simpa [M', U] using
        supports_conjugate_diagonal_re_eq_zero (M := M) (N := N) hN hSupport
          (i := j) hj
    exact (posSemidef_zero_diag_re_zero_row_col hM' hdiag i).2

/-- The spectral support projector of a supporting PSD matrix fixes every PSD
matrix supported by it, on both the left and the right.

This is the finite-dimensional support-compression algebra needed when a
singular reference is first restricted to its support before applying a
full-rank argument. -/
theorem supportProjector_fixes_of_supports
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    let Pi : CMatrix a :=
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
    Pi * M = M ∧ M * Pi = M := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hN.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  let M' : CMatrix a := star (U : CMatrix a) * M * (U : CMatrix a)
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 := by
    simp [U, Unitary.coe_star_mul_self hN.isHermitian.eigenvectorUnitary]
  have hUUstar : (U : CMatrix a) * star (U : CMatrix a) = 1 := by
    simp [U]
  have hPi_spec :
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian =
        (U : CMatrix a) * P * star (U : CMatrix a) := by
    simpa [U, P] using psdInvSqrt_support_eq hN
  have hM_reconstruct : (U : CMatrix a) * M' * star (U : CMatrix a) = M := by
    calc
      (U : CMatrix a) * M' * star (U : CMatrix a)
          = (U : CMatrix a) * (star (U : CMatrix a) * M *
              (U : CMatrix a)) * star (U : CMatrix a) := by rfl
      _ = ((U : CMatrix a) * star (U : CMatrix a)) * M *
            ((U : CMatrix a) * star (U : CMatrix a)) := by noncomm_ring
      _ = M := by simp [hUUstar]
  have hP_left : P * M' = M' := by
    ext i j
    by_cases hi : 0 < hN.isHermitian.eigenvalues i
    · simp [P, Matrix.mul_apply, Matrix.diagonal, hi]
    · have hzero : hN.isHermitian.eigenvalues i = 0 := by
        have hnn := hN.eigenvalues_nonneg i
        exact le_antisymm (not_lt.mp hi) hnn
      have hMij : M' i j = 0 := by
        simpa [M', U] using
          supports_conjugate_entry_eq_zero_of_left_or_right_zero
            (M := M) (N := N) hM hN hSupport (i := i) (j := j)
            (Or.inl hzero)
      simp [P, Matrix.mul_apply, Matrix.diagonal, hi, hMij]
  have hP_right : M' * P = M' := by
    ext i j
    by_cases hj : 0 < hN.isHermitian.eigenvalues j
    · simp [P, Matrix.mul_apply, Matrix.diagonal, hj]
    · have hzero : hN.isHermitian.eigenvalues j = 0 := by
        have hnn := hN.eigenvalues_nonneg j
        exact le_antisymm (not_lt.mp hj) hnn
      have hMij : M' i j = 0 := by
        simpa [M', U] using
          supports_conjugate_entry_eq_zero_of_left_or_right_zero
            (M := M) (N := N) hM hN hSupport (i := i) (j := j)
            (Or.inr hzero)
      simp [P, Matrix.mul_apply, Matrix.diagonal, hj, hMij]
  constructor
  · calc
      (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian) * M
          = ((U : CMatrix a) * P * star (U : CMatrix a)) *
              ((U : CMatrix a) * M' * star (U : CMatrix a)) := by
                rw [hPi_spec, hM_reconstruct]
      _ = (U : CMatrix a) * (P * M') * star (U : CMatrix a) := by
            calc
              ((U : CMatrix a) * P * star (U : CMatrix a)) *
                  ((U : CMatrix a) * M' * star (U : CMatrix a))
                  = (U : CMatrix a) * P * (star (U : CMatrix a) *
                      (U : CMatrix a)) * M' * star (U : CMatrix a) := by
                    noncomm_ring
              _ = (U : CMatrix a) * P * 1 * M' * star (U : CMatrix a) := by
                    rw [hUstarU]
              _ = (U : CMatrix a) * (P * M') * star (U : CMatrix a) := by
                    noncomm_ring
      _ = M := by
            rw [hP_left, hM_reconstruct]
  · calc
      M * (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian)
          = ((U : CMatrix a) * M' * star (U : CMatrix a)) *
              ((U : CMatrix a) * P * star (U : CMatrix a)) := by
                rw [hPi_spec, hM_reconstruct]
      _ = (U : CMatrix a) * (M' * P) * star (U : CMatrix a) := by
            calc
              ((U : CMatrix a) * M' * star (U : CMatrix a)) *
                  ((U : CMatrix a) * P * star (U : CMatrix a))
                  = (U : CMatrix a) * M' * (star (U : CMatrix a) *
                      (U : CMatrix a)) * P * star (U : CMatrix a) := by
                    noncomm_ring
              _ = (U : CMatrix a) * M' * 1 * P * star (U : CMatrix a) := by
                    rw [hUstarU]
              _ = (U : CMatrix a) * (M' * P) * star (U : CMatrix a) := by
                    noncomm_ring
      _ = M := by
            rw [hP_right, hM_reconstruct]

/-- The spectral support projector fixes every matrix supported by a PSD
reference on the right.  Unlike `supportProjector_fixes_of_supports`, this
single-sided form does not require the supported matrix to be PSD. -/
theorem supportProjector_right_fixes_of_supports
    {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    let Pi : CMatrix a :=
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
    M * Pi = M := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hN.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  let M' : CMatrix a := star (U : CMatrix a) * M * (U : CMatrix a)
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 := by
    simp [U, Unitary.coe_star_mul_self hN.isHermitian.eigenvectorUnitary]
  have hUUstar : (U : CMatrix a) * star (U : CMatrix a) = 1 := by
    simp [U]
  have hPi_spec :
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian =
        (U : CMatrix a) * P * star (U : CMatrix a) := by
    simpa [U, P] using psdInvSqrt_support_eq hN
  have hM_reconstruct : (U : CMatrix a) * M' * star (U : CMatrix a) = M := by
    calc
      (U : CMatrix a) * M' * star (U : CMatrix a)
          = (U : CMatrix a) * (star (U : CMatrix a) * M *
              (U : CMatrix a)) * star (U : CMatrix a) := by rfl
      _ = ((U : CMatrix a) * star (U : CMatrix a)) * M *
            ((U : CMatrix a) * star (U : CMatrix a)) := by noncomm_ring
      _ = M := by simp [hUUstar]
  have hP_right : M' * P = M' := by
    ext i j
    by_cases hj : 0 < hN.isHermitian.eigenvalues j
    · simp [P, Matrix.mul_apply, Matrix.diagonal, hj]
    · have hzero : hN.isHermitian.eigenvalues j = 0 := by
        have hnn := hN.eigenvalues_nonneg j
        exact le_antisymm (not_lt.mp hj) hnn
      have hMij : M' i j = 0 := by
        simpa [M', U] using
          supports_conjugate_entry_eq_zero_of_right_zero
            (M := M) (N := N) hN hSupport (i := i) (j := j) hzero
      simp [P, Matrix.mul_apply, Matrix.diagonal, hj, hMij]
  calc
    M * (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian)
        = ((U : CMatrix a) * M' * star (U : CMatrix a)) *
            ((U : CMatrix a) * P * star (U : CMatrix a)) := by
              rw [hPi_spec, hM_reconstruct]
    _ = (U : CMatrix a) * (M' * P) * star (U : CMatrix a) := by
          calc
            ((U : CMatrix a) * M' * star (U : CMatrix a)) *
                ((U : CMatrix a) * P * star (U : CMatrix a))
                = (U : CMatrix a) * M' * (star (U : CMatrix a) *
                    (U : CMatrix a)) * P * star (U : CMatrix a) := by
                  noncomm_ring
            _ = (U : CMatrix a) * M' * 1 * P * star (U : CMatrix a) := by
                  rw [hUstarU]
            _ = (U : CMatrix a) * (M' * P) * star (U : CMatrix a) := by
                  noncomm_ring
    _ = M := by
          rw [hP_right, hM_reconstruct]

/-- The spectral support projector of a PSD matrix is supported by that PSD
matrix. -/
theorem supportProjector_supports
    (N : CMatrix a) (hN : N.PosSemidef) :
    Matrix.Supports
      (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian)
      N := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let d : a → ℝ := fun i => hN.isHermitian.eigenvalues i
  let p : a → ℝ := fun i => if 0 < hN.isHermitian.eigenvalues i then 1 else 0
  let D : CMatrix a :=
    Matrix.diagonal fun i => ((d i : ℝ) : ℂ)
  let P : CMatrix a := Matrix.diagonal (fun i =>
    ((p i : ℝ) : ℂ))
  have hN_spec : N = (U : CMatrix a) * D * star (U : CMatrix a) := by
    have hspec := hN.isHermitian.spectral_theorem
    -- 4.34: `spectral_theorem` now states the diagonal with
    -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
    -- pointwise coercion used here.
    rw [show (RCLike.ofReal ∘ hN.isHermitian.eigenvalues) =
          (fun i => ((hN.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
    simpa [U, D, d, Matrix.IsHermitian.spectral_theorem,
      Unitary.conjStarAlgAut_apply]
      using hspec
  have hPi_spec :
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian =
        (U : CMatrix a) * P * star (U : CMatrix a) := by
    have hP :
        P = Matrix.diagonal (fun i =>
          if 0 < hN.isHermitian.eigenvalues i then (1 : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : 0 < hN.isHermitian.eigenvalues i
        · simp [P, p, hi]
        · simp [P, p, hi]
      · simp [P, Matrix.diagonal, hij]
    rw [hP]
    simpa [U] using psdInvSqrt_support_eq hN
  have hdiag : Matrix.Supports P D := by
    change Matrix.Supports
      (Matrix.diagonal fun i => ((p i : ℝ) : ℂ))
      (Matrix.diagonal fun i => ((d i : ℝ) : ℂ))
    apply Matrix.Supports.diagonal_of_real_zero_imp_zero
    intro i hi
    have hnot : ¬ 0 < hN.isHermitian.eigenvalues i := by
      change hN.isHermitian.eigenvalues i = 0 at hi
      rw [hi]
      exact lt_irrefl 0
    simp [p, d, hi]
  have hconj := Matrix.Supports.unitary_conj hdiag U
  change Matrix.Supports
      ((U : CMatrix a) * P * star (U : CMatrix a))
      ((U : CMatrix a) * D * star (U : CMatrix a)) at hconj
  rw [← hPi_spec, ← hN_spec] at hconj
  exact hconj

/-- The positive spectral support indices of a PSD matrix.  Compressing to
this subtype turns the reference into a positive-definite matrix on its
support. -/
def psdSupportIndex (N : CMatrix a) (hN : N.PosSemidef) : Type u :=
  {i : a // 0 < hN.isHermitian.eigenvalues i}

instance psdSupportIndex_fintype (N : CMatrix a) (hN : N.PosSemidef) :
    Fintype (psdSupportIndex N hN) := by
  unfold psdSupportIndex
  infer_instance

instance psdSupportIndex_decidableEq (N : CMatrix a) (hN : N.PosSemidef) :
    DecidableEq (psdSupportIndex N hN) := by
  unfold psdSupportIndex
  infer_instance

/-- The rectangular isometry whose columns are the eigenvectors of the
positive spectral support of a PSD matrix. -/
def psdSupportIsometry (N : CMatrix a) (hN : N.PosSemidef) :
    Matrix a (psdSupportIndex N hN) ℂ :=
  fun row idx => (hN.isHermitian.eigenvectorUnitary : CMatrix a) row idx.1

/-- The support-column matrix is an isometry. -/
theorem psdSupportIsometry_isometry (N : CMatrix a) (hN : N.PosSemidef) :
    Matrix.conjTranspose (psdSupportIsometry N hN) *
        psdSupportIsometry N hN =
      (1 : CMatrix (psdSupportIndex N hN)) := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  ext i j
  have h :=
    congrArg (fun M : CMatrix a => M i.1 j.1)
      (Unitary.coe_star_mul_self U)
  by_cases hij : i = j
  · subst j
    simpa [psdSupportIsometry, U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] using h
  · have hval : (i : psdSupportIndex N hN).1 ≠ j.1 := by
      intro hraw
      exact hij (Subtype.ext hraw)
    simpa [psdSupportIsometry, U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, hij, hval] using h

/-- The range projection of the support isometry is the spectral support
projector of the PSD matrix. -/
theorem psdSupportIsometry_mul_conjTranspose_eq_supportProjector
    (N : CMatrix a) (hN : N.PosSemidef) :
    psdSupportIsometry N hN *
        Matrix.conjTranspose (psdSupportIsometry N hN) =
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hN.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  have hPi_spec :
      psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian =
        (U : CMatrix a) * P * star (U : CMatrix a) := by
    simpa [U, P] using psdInvSqrt_support_eq hN
  rw [hPi_spec]
  ext i j
  let f : a → ℂ := fun x =>
    (U : CMatrix a) i x * star ((U : CMatrix a) j x)
  have hsub :
      (∑ x : psdSupportIndex N hN,
          (U : CMatrix a) i x.1 * star ((U : CMatrix a) j x.1)) =
        ∑ x ∈ (Finset.univ : Finset a) with
          0 < hN.isHermitian.eigenvalues x, f x := by
    -- 4.34: `Finset.sum_subtype_eq_sum_filter` sums over the finset
    -- `Finset.subtype p univ`; bridge it to the subtype's Fintype sum.
    have h := Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset a))
      (p := fun x => 0 < hN.isHermitian.eigenvalues x)
      (f := f)
    rw [Finset.subtype_univ] at h
    exact h

  simp only [psdSupportIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal, P, U]
  rw [hsub]
  simp [Finset.sum_filter, f, U]

/-- Compression to the positive spectral support of a PSD reference. -/
def psdSupportCompress (N : CMatrix a) (hN : N.PosSemidef)
    (M : CMatrix a) : CMatrix (psdSupportIndex N hN) :=
  Matrix.conjTranspose (psdSupportIsometry N hN) * M *
    psdSupportIsometry N hN

/-- Support compression preserves positive semidefiniteness. -/
theorem psdSupportCompress_posSemidef
    (N : CMatrix a) (hN : N.PosSemidef)
    {M : CMatrix a} (hM : M.PosSemidef) :
    (psdSupportCompress N hN M).PosSemidef := by
  simpa [psdSupportCompress] using
    Matrix.PosSemidef.conjTranspose_mul_mul_same hM
      (psdSupportIsometry N hN)

/-- Embedding into the positive spectral support preserves trace. -/
theorem psdSupportIsometry_conj_trace
    (N : CMatrix a) (hN : N.PosSemidef)
    (X : CMatrix (psdSupportIndex N hN)) :
    (psdSupportIsometry N hN * X *
        Matrix.conjTranspose (psdSupportIsometry N hN)).trace = X.trace := by
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  calc
    (V * X * Matrix.conjTranspose V).trace =
        ((V * X) * Matrix.conjTranspose V).trace := by
          simp [Matrix.mul_assoc]
    _ = (Matrix.conjTranspose V * (V * X)).trace := by
          rw [Matrix.trace_mul_comm]
    _ = ((Matrix.conjTranspose V * V) * X).trace := by
          simp [Matrix.mul_assoc]
    _ = X.trace := by
          rw [psdSupportIsometry_isometry N hN]
          simp

/-- Operators embedded into the positive spectral support of a PSD reference
are supported by that reference. -/
theorem psdSupportIsometry_conj_supports
    (N : CMatrix a) (hN : N.PosSemidef)
    (X : CMatrix (psdSupportIndex N hN)) :
    Matrix.Supports
      (psdSupportIsometry N hN * X *
        Matrix.conjTranspose (psdSupportIsometry N hN))
      N := by
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  let Pi : CMatrix a :=
    psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
  have hVV : V * Matrix.conjTranspose V = Pi := by
    simpa [V, Pi] using
      psdSupportIsometry_mul_conjTranspose_eq_supportProjector N hN
  have hfix : (V * X * Matrix.conjTranspose V) * Pi =
      V * X * Matrix.conjTranspose V := by
    calc
      (V * X * Matrix.conjTranspose V) * Pi =
          (V * X * Matrix.conjTranspose V) *
            (V * Matrix.conjTranspose V) := by rw [hVV]
      _ = V * X * (Matrix.conjTranspose V * V) * Matrix.conjTranspose V := by
            simp [Matrix.mul_assoc]
      _ = V * X * Matrix.conjTranspose V := by
            rw [psdSupportIsometry_isometry N hN]
            simp [Matrix.mul_assoc]
  have hMPi :
      Matrix.Supports (V * X * Matrix.conjTranspose V) Pi :=
    Matrix.Supports.of_mul_right_eq_self hfix
  have hPiN : Matrix.Supports Pi N := by
    simpa [Pi] using supportProjector_supports N hN
  exact Matrix.Supports.trans hMPi hPiN

/-- A matrix supported by `N` is exactly recovered after compression to the
positive spectral support of `N` and re-embedding by the support isometry. -/
theorem psdSupportCompress_reconstruct_of_supports
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
    V * psdSupportCompress N hN M * Matrix.conjTranspose V = M := by
  classical
  dsimp
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  let Pi : CMatrix a :=
    psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
  have hVV : V * Matrix.conjTranspose V = Pi := by
    simpa [V, Pi] using
      psdSupportIsometry_mul_conjTranspose_eq_supportProjector N hN
  have hfix :=
    supportProjector_fixes_of_supports (M := M) (N := N) hM hN hSupport
  calc
    V * psdSupportCompress N hN M * Matrix.conjTranspose V
        = (V * Matrix.conjTranspose V) * M *
            (V * Matrix.conjTranspose V) := by
          simp [psdSupportCompress, V, Matrix.mul_assoc]
    _ = Pi * M * Pi := by rw [hVV]
    _ = M := by
          rw [show Pi * M = M from by simpa [Pi] using hfix.1]
          rw [show M * Pi = M from by simpa [Pi] using hfix.2]

/-- Compression to the positive spectral support preserves trace for supported
PSD matrices. -/
theorem psdSupportCompress_trace_of_supports
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    (psdSupportCompress N hN M).trace = M.trace := by
  classical
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  have hrec :
      V * psdSupportCompress N hN M * Matrix.conjTranspose V = M := by
    simpa [V] using
      psdSupportCompress_reconstruct_of_supports
        (M := M) (N := N) hM hN hSupport
  have htrace := congrArg Matrix.trace hrec
  rw [Matrix.trace_mul_cycle, psdSupportIsometry_isometry, Matrix.one_mul] at htrace
  exact htrace

/-- Compression to the positive support preserves trace for any matrix with
right support contained in the PSD reference. -/
theorem psdSupportCompress_trace_of_supports_right
    {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    (psdSupportCompress N hN M).trace = M.trace := by
  classical
  let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
  let Pi : CMatrix a :=
    psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
  have hVV : V * Matrix.conjTranspose V = Pi := by
    simpa [V, Pi] using
      psdSupportIsometry_mul_conjTranspose_eq_supportProjector N hN
  have hright : M * Pi = M := by
    simpa [Pi] using
      supportProjector_right_fixes_of_supports (M := M) (N := N) hN hSupport
  calc
    (psdSupportCompress N hN M).trace =
        (Matrix.conjTranspose V * M * V).trace := by
          rfl
    _ = ((V * Matrix.conjTranspose V) * M).trace := by
          rw [Matrix.trace_mul_cycle]
    _ = (M * (V * Matrix.conjTranspose V)).trace := by
          rw [Matrix.trace_mul_comm]
    _ = (M * Pi).trace := by
          rw [hVV]
    _ = M.trace := by
          rw [hright]

/-- A PSD reference is reconstructed from its support compression. -/
theorem psdSupportCompress_reconstruct_self
    (N : CMatrix a) (hN : N.PosSemidef) :
    let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
    V * psdSupportCompress N hN N * Matrix.conjTranspose V = N := by
  exact
    psdSupportCompress_reconstruct_of_supports
      (M := N) (N := N) hN hN (Matrix.Supports.refl N)

/-- If a trace-one PSD matrix is supported by a PSD reference, then the
reference has nonempty positive spectral support. -/
theorem psdSupportIndex_nonempty_of_trace_one_supports
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hMtr : M.trace = 1) (hSupport : Matrix.Supports M N) :
    Nonempty (psdSupportIndex N hN) := by
  classical
  by_contra hnon
  -- 4.34: plain `have` (not `haveI`) — linter.style.haveILetI flags `haveI`
  -- in Prop proofs; `have` still registers the instance downstream.
  have : IsEmpty (psdSupportIndex N hN) := not_nonempty_iff.mp hnon
  have htrace :=
    psdSupportCompress_trace_of_supports
      (M := M) (N := N) hM hN hSupport
  have hzero : (psdSupportCompress N hN M).trace = 0 := by
    simp [Matrix.trace]
  have hone : (psdSupportCompress N hN M).trace = 1 := by
    calc
      (psdSupportCompress N hN M).trace = 0 := hzero
      _ = M.trace := by simpa using htrace
      _ = 1 := hMtr
  exact zero_ne_one (hzero.symm.trans hone)

/-- Compressing a PSD matrix to its own positive spectral support gives the
diagonal matrix of strictly positive eigenvalues. -/
theorem psdSupportCompress_self_eq_diagonal
    (N : CMatrix a) (hN : N.PosSemidef) :
    psdSupportCompress N hN N =
      (Matrix.diagonal fun i : psdSupportIndex N hN =>
        ((hN.isHermitian.eigenvalues i.1 : ℝ) : ℂ)) := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let D : CMatrix a :=
    Matrix.diagonal fun i => ((hN.isHermitian.eigenvalues i : ℝ) : ℂ)
  have hspec :
      N = (U : CMatrix a) * D * star (U : CMatrix a) := by
    have hspec0 := hN.isHermitian.spectral_theorem
    -- 4.34: `spectral_theorem` now states the diagonal with
    -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
    -- pointwise coercion used here.
    rw [show (RCLike.ofReal ∘ hN.isHermitian.eigenvalues) =
          (fun i => ((hN.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec0
    simpa [U, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hspec0
  have hdiag :
      star (U : CMatrix a) * N * (U : CMatrix a) = D := by
    have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 := by
      simp [U]
    calc
      star (U : CMatrix a) * N * (U : CMatrix a)
          = star (U : CMatrix a) *
              ((U : CMatrix a) * D * star (U : CMatrix a)) *
                (U : CMatrix a) := by rw [hspec]
      _ = (star (U : CMatrix a) * (U : CMatrix a)) * D *
            (star (U : CMatrix a) * (U : CMatrix a)) := by
            noncomm_ring
      _ = D := by simp [hUstarU]
  ext i j
  have hentry :=
    congrArg (fun M : CMatrix a => M i.1 j.1) hdiag
  by_cases hij : i = j
  · subst j
    simpa [psdSupportCompress, psdSupportIsometry, U, D, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.one_apply] using hentry
  · have hval : (i : psdSupportIndex N hN).1 ≠ j.1 := by
      intro hraw
      exact hij (Subtype.ext hraw)
    simpa [psdSupportCompress, psdSupportIsometry, U, D, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.one_apply, hij, hval]
      using hentry

/-- A PSD reference becomes positive definite after compression to its
positive spectral support. -/
theorem psdSupportCompress_self_posDef
    (N : CMatrix a) (hN : N.PosSemidef) :
    (psdSupportCompress N hN N).PosDef := by
  rw [psdSupportCompress_self_eq_diagonal]
  rw [Matrix.posDef_diagonal_iff]
  intro i
  change 0 < ((hN.isHermitian.eigenvalues i.1 : ℝ) : ℂ)
  exact_mod_cast i.2

/-- A state supported by a PSD reference compresses to a state on the
reference's positive spectral support. -/
noncomputable def psdSupportCompressedState
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    State (psdSupportIndex σ hσ) where
  matrix := psdSupportCompress σ hσ ρ.matrix
  pos := psdSupportCompress_posSemidef σ hσ ρ.pos
  trace_eq_one := by
    have htrace :=
      psdSupportCompress_trace_of_supports
        (M := ρ.matrix) (N := σ) ρ.pos hσ hSupport
    simpa [htrace] using ρ.trace_eq_one

theorem psdSupportCompressedState_reference_posDef
    {σ : CMatrix a} (hσ : σ.PosSemidef) :
    (psdSupportCompress σ hσ σ).PosDef :=
  psdSupportCompress_self_posDef σ hσ

theorem psdSupportCompressedState_support_nonempty
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Nonempty (psdSupportIndex σ hσ) :=
  psdSupportIndex_nonempty_of_trace_one_supports
    ρ.pos hσ ρ.trace_eq_one hSupport

/-- Any nonzero real power of a PSD reference is recovered by compressing the
reference to its positive spectral support, taking the power there, and
embedding back.  This is the support-domain power identity needed for the
high-`α` finite branch, where the reference exponent is negative. -/
theorem cMatrix_rpow_psdSupportCompress_reconstruct_self
    (N : CMatrix a) (hN : N.PosSemidef) {s : ℝ} (hs : s ≠ 0) :
    let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
    V * CFC.rpow (psdSupportCompress N hN N) s * Matrix.conjTranspose V =
      CFC.rpow N s := by
  classical
  dsimp
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let d : a → ℝ := fun i => hN.isHermitian.eigenvalues i
  have hcomp :
      psdSupportCompress N hN N =
        (Matrix.diagonal fun i : psdSupportIndex N hN =>
          ((d i.1 : ℝ) : ℂ)) := by
    simpa [d] using psdSupportCompress_self_eq_diagonal N hN
  have hcomp_pow :
      CFC.rpow (psdSupportCompress N hN N) s =
        (Matrix.diagonal fun i : psdSupportIndex N hN =>
          ((d i.1 ^ s : ℝ) : ℂ)) := by
    rw [hcomp]
    exact cMatrix_rpow_diagonal_ofReal
      (fun i : psdSupportIndex N hN => d i.1)
      (fun i => le_of_lt i.2) s
  have hNpow :
      CFC.rpow N s =
        (U : CMatrix a) *
          Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) *
            star (U : CMatrix a) := by
    simpa [U, d] using cMatrix_rpow_eq_eigenbasis_diagonal hN s
  rw [show N ^ s =
        (U : CMatrix a) *
          Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) *
            star (U : CMatrix a) from hNpow,
      show (psdSupportCompress N hN N) ^ s =
        (Matrix.diagonal fun i : psdSupportIndex N hN =>
          ((d i.1 ^ s : ℝ) : ℂ)) from hcomp_pow]
  ext i j
  let f : a → ℂ := fun x =>
    (U : CMatrix a) i x * ((d x ^ s : ℝ) : ℂ) *
      star ((U : CMatrix a) j x)
  have hsub :
      (∑ x : psdSupportIndex N hN,
          (U : CMatrix a) i x.1 * ((d x.1 ^ s : ℝ) : ℂ) *
            star ((U : CMatrix a) j x.1)) =
        ∑ x ∈ (Finset.univ : Finset a) with 0 < d x, f x := by
    -- 4.34: `Finset.sum_subtype_eq_sum_filter` sums over the finset
    -- `Finset.subtype p univ`; bridge it to the subtype's Fintype sum.
    have h := Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset a))
      (p := fun x => 0 < d x)
      (f := f)
    rw [Finset.subtype_univ] at h
    exact h

  have hfilter :
      (∑ x ∈ (Finset.univ : Finset a) with 0 < d x, f x) =
        ∑ x, f x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxpos : 0 < d x
    · simp [hxpos]
    · have hdx : d x = 0 := by
        exact le_antisymm (not_lt.mp hxpos) (hN.eigenvalues_nonneg x)
      have hxpow : d x ^ s = 0 := by
        simpa [hdx] using Real.zero_rpow hs
      simp [hxpos, f, hxpow]
  simpa [psdSupportIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal, f, U] using hsub.trans hfilter

/-- Schur-Horn/Jensen control of diagonal `q`-powers by the spectral
`q`-power trace for PSD matrices. -/
theorem posSemidef_sum_diagonal_re_rpow_le_psdTracePower
    {B : CMatrix a} (hB : B.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i, (B i i).re ^ q) ≤ psdTracePower B hB q := by
  classical
  have hpoint :
      ∀ i, (B i i).re ^ q ≤
        ∑ j, Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
          hB.isHermitian.eigenvalues j ^ q :=
    fun i => posSemidef_diagonal_re_rpow_le_eigenvalue_weighted_rpow hB hq i
  have hsum_le :
      (∑ i, (B i i).re ^ q) ≤
        ∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ q :=
    Finset.sum_le_sum fun i _ => hpoint i
  have hdouble :
      (∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ q) =
        ∑ j, hB.isHermitian.eigenvalues j ^ q := by
    calc
      (∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ q)
          = ∑ j, ∑ i,
              Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
                hB.isHermitian.eigenvalues j ^ q := by
              rw [Finset.sum_comm]
      _ = ∑ j,
              (∑ i, Complex.normSq
                ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j)) *
                hB.isHermitian.eigenvalues j ^ q := by
              simp [Finset.sum_mul]
      _ = ∑ j, hB.isHermitian.eigenvalues j ^ q := by
              simp_rw [unitary_col_normSq_sum hB.isHermitian.eigenvectorUnitary]
              simp
  rw [psdTracePower_eq_sum_eigenvalues_rpow]
  exact hsum_le.trans_eq hdouble

@[simp]
theorem psdTracePower_eq (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) :
    psdTracePower A hA p = (CFC.rpow A p).trace.re :=
  rfl

/-- PSD power traces are nonnegative. -/
theorem psdTracePower_nonneg (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) :
    0 ≤ psdTracePower A hA p :=
  (Matrix.PosSemidef.trace_nonneg (cMatrix_rpow_posSemidef (A := A) (s := p) hA)).1

/-- A nonzero PSD matrix has strictly positive `p`-power trace. -/
theorem psdTracePower_pos_of_ne_zero
    (A : CMatrix a) (hA : A.PosSemidef) {p : ℝ}
    (hAne : A ≠ 0) :
    0 < psdTracePower A hA p := by
  classical
  rw [psdTracePower_eq_sum_eigenvalues_rpow]
  have hexists : ∃ i, hA.isHermitian.eigenvalues i ≠ 0 := by
    by_contra hno
    have hzero : hA.isHermitian.eigenvalues = 0 := by
      funext i
      exact not_not.mp (by
        intro hi
        exact hno ⟨i, hi⟩)
    exact hAne ((hA.isHermitian.eigenvalues_eq_zero_iff).mp hzero)
  rcases hexists with ⟨i, hi⟩
  exact Finset.sum_pos' (fun j _ =>
      Real.rpow_nonneg (hA.eigenvalues_nonneg j) p)
    ⟨i, Finset.mem_univ i,
      Real.rpow_pos_of_pos (lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hi)) p⟩

/-- Scaling a positive-definite matrix by the inverse `q`-power trace factor
normalizes its `q`-power trace to one. -/
theorem psdTracePower_normalized_real_smul_eq_one_of_posDef [Nonempty a]
    {C : CMatrix a} (hC : C.PosDef) {q : ℝ} (hq : 0 < q) :
    psdTracePower
        (((psdTracePower C hC.posSemidef q) ^ (-(1 / q))) • C : CMatrix a)
        (Matrix.PosSemidef.smul hC.posSemidef
          (Real.rpow_nonneg (psdTracePower_nonneg C hC.posSemidef q) (-(1 / q))))
        q = 1 := by
  let S : ℝ := psdTracePower C hC.posSemidef q
  have hCne : C ≠ 0 := by
    intro hzero
    have htr : (0 : ℂ) < C.trace := Matrix.PosDef.trace_pos hC
    rw [hzero] at htr
    simp at htr
  have hSpos : 0 < S := by
    simpa [S] using psdTracePower_pos_of_ne_zero C hC.posSemidef hCne
  have hSnonneg : 0 ≤ S := le_of_lt hSpos
  have hscale_nonneg : 0 ≤ S ^ (-(1 / q)) := Real.rpow_nonneg hSnonneg _
  change psdTracePower ((S ^ (-(1 / q))) • C : CMatrix a)
      (Matrix.PosSemidef.smul hC.posSemidef
        (Real.rpow_nonneg hSnonneg (-(1 / q)))) q = 1
  rw [psdTracePower_real_smul_posSemidef hC.posSemidef hscale_nonneg]
  have hpow : (S ^ (-(1 / q))) ^ q = S⁻¹ := by
    calc
      (S ^ (-(1 / q))) ^ q = S ^ (-(1 / q) * q) := by
        rw [← Real.rpow_mul hSpos.le]
      _ = S ^ (-1 : ℝ) := by
        congr 1
        field_simp [ne_of_gt hq]
      _ = S⁻¹ := by
        rw [Real.rpow_neg_one]
  rw [hpow]
  change S⁻¹ * S = 1
  field_simp [ne_of_gt hSpos]

/-- Scaling a nonzero PSD matrix by the inverse `q`-power trace factor
normalizes its `q`-power trace to one. -/
theorem psdTracePower_normalized_real_smul_eq_one_of_ne_zero
    {C : CMatrix a} (hC : C.PosSemidef) (hCne : C ≠ 0) {q : ℝ}
    (hq : 0 < q) :
    psdTracePower
        (((psdTracePower C hC q) ^ (-(1 / q))) • C : CMatrix a)
        (Matrix.PosSemidef.smul hC
          (Real.rpow_nonneg (psdTracePower_nonneg C hC q) (-(1 / q))))
        q = 1 := by
  let S : ℝ := psdTracePower C hC q
  have hSpos : 0 < S := by
    simpa [S] using psdTracePower_pos_of_ne_zero C hC hCne
  have hSnonneg : 0 ≤ S := le_of_lt hSpos
  have hscale_nonneg : 0 ≤ S ^ (-(1 / q)) := Real.rpow_nonneg hSnonneg _
  change psdTracePower ((S ^ (-(1 / q))) • C : CMatrix a)
      (Matrix.PosSemidef.smul hC
        (Real.rpow_nonneg hSnonneg (-(1 / q)))) q = 1
  rw [psdTracePower_real_smul_posSemidef hC hscale_nonneg]
  have hpow : (S ^ (-(1 / q))) ^ q = S⁻¹ := by
    calc
      (S ^ (-(1 / q))) ^ q = S ^ (-(1 / q) * q) := by
        rw [← Real.rpow_mul hSpos.le]
      _ = S ^ (-1 : ℝ) := by
        congr 1
        field_simp [ne_of_gt hq]
      _ = S⁻¹ := by
        rw [Real.rpow_neg_one]
  rw [hpow]
  change S⁻¹ * S = 1
  field_simp [ne_of_gt hSpos]

/-- A mathematically valid order for a finite-dimensional Schatten norm. -/
def SchattenOrder := {p : ℝ // 0 < p}

namespace SchattenOrder

instance : Coe SchattenOrder ℝ := ⟨fun p => p.1⟩

end SchattenOrder

/-- The unconstrained spectral expression underlying the PSD Schatten norm.

This helper is intentionally kept under `QIT.Internal`: at nonpositive orders
it is a totalized real expression, not a source-faithful Schatten norm. -/
def Internal.psdSchattenExpression
    (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) : ℝ :=
  Real.rpow (psdTracePower A hA p) (1 / p)

/-- The Schatten `p`-norm of a positive semidefinite matrix at a positive order. -/
def psdSchattenPNorm
    (A : CMatrix a) (hA : A.PosSemidef) (p : SchattenOrder) : ℝ :=
  Internal.psdSchattenExpression A hA p

/-- PSD Schatten `p`-norm expressions are nonnegative. -/
theorem psdSchattenPNorm_nonneg
    (A : CMatrix a) (hA : A.PosSemidef) (p : SchattenOrder) :
    0 ≤ psdSchattenPNorm A hA p :=
  Real.rpow_nonneg (psdTracePower_nonneg A hA p) _

/-- A nonzero PSD matrix has strictly positive spectral Schatten `p`-norm
expression. -/
theorem psdSchattenPNorm_pos_of_ne_zero
    (A : CMatrix a) (hA : A.PosSemidef) {p : SchattenOrder}
    (hAne : A ≠ 0) :
    0 < psdSchattenPNorm A hA p :=
  Real.rpow_pos_of_pos (psdTracePower_pos_of_ne_zero A hA hAne) (1 / (p : ℝ))

/-- A positive-definite matrix has strictly positive spectral Schatten
`p`-norm expression on any nonempty finite space. -/
theorem psdSchattenPNorm_pos_of_posDef [Nonempty a]
    {A : CMatrix a} (hA : A.PosDef) {p : SchattenOrder} :
    0 < psdSchattenPNorm A hA.posSemidef p := by
  have hAne : A ≠ 0 := by
    intro hzero
    have htr : (0 : ℂ) < A.trace := Matrix.PosDef.trace_pos hA
    rw [hzero] at htr
    simp at htr
  exact psdSchattenPNorm_pos_of_ne_zero A hA.posSemidef hAne

/-- Noncommutative Holder upper bound for PSD trace pairings, expressed with
PSD spectral Schatten expressions.  If the right factor has normalized
`q`-power trace, the real trace pairing is bounded by the left factor's
Schatten `p` expression. -/
theorem posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
    {M B : CMatrix a} (hM : M.PosSemidef) (hB : B.PosSemidef)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hq : 1 ≤ q)
    (hBq : psdTracePower B hB q ≤ 1) :
    ((M * B).trace).re ≤ psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hM.isHermitian.eigenvectorUnitary
  let B' : CMatrix a := star (U : CMatrix a) * B * (U : CMatrix a)
  have hB' : B'.PosSemidef := by
    simpa [B'] using posSemidef_unitary_conj hB U
  have htrace :
      ((M * B).trace).re =
        ∑ i ∈ (Finset.univ : Finset a),
          hM.isHermitian.eigenvalues i * (B' i i).re := by
    simpa [U, B'] using
      posSemidef_trace_mul_eq_eigenvalue_conjugate_diag_sum (M := M) (B := B) hM
  have hholder :
      ∑ i ∈ (Finset.univ : Finset a),
          hM.isHermitian.eigenvalues i * (B' i i).re ≤
        (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^ (1 / p) *
          (∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q) ^ (1 / q) :=
    Real.inner_le_Lp_mul_Lq_of_nonneg
      (s := (Finset.univ : Finset a))
      (f := fun i => hM.isHermitian.eigenvalues i)
      (g := fun i => (B' i i).re)
      hpq
      (fun i _ => hM.eigenvalues_nonneg i)
      (fun i _ => posSemidef_diagonal_re_nonneg hB' i)
  have hMnorm :
      (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^ (1 / p) =
        psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by
    -- 4.34: local rfl unfold instead of `rw [psdSchattenPNorm, ...]`.
    have he : psdSchattenPNorm M hM ⟨p, hpq.pos⟩ =
        Real.rpow (psdTracePower M hM p) (1 / p) := rfl
    rw [he, psdTracePower_eq_sum_eigenvalues_rpow]

    simp
  have hBpower_conj :
      psdTracePower B' hB' q = psdTracePower B hB q := by
    dsimp [B']
    exact psdTracePower_unitary_conj U hB (p := q) (le_of_lt hpq.symm.pos)
  have hBdiag_sum_le_one :
      ∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q ≤ 1 := by
    have hdiag_le := posSemidef_sum_diagonal_re_rpow_le_psdTracePower hB' hq
    have hpower_le : psdTracePower B' hB' q ≤ 1 := by
      rw [hBpower_conj]
      exact hBq
    have hdiag_le' :
        ∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q ≤ psdTracePower B' hB' q := by
      simpa using hdiag_le
    exact hdiag_le'.trans hpower_le
  have hBdiag_sum_nonneg :
      0 ≤ ∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q := by
    exact Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (posSemidef_diagonal_re_nonneg hB' i) q
  have hBnorm_le :
      (∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q) ^ (1 / q) ≤ 1 :=
    Real.rpow_le_one hBdiag_sum_nonneg hBdiag_sum_le_one hpq.symm.one_div_nonneg
  calc
    ((M * B).trace).re =
        ∑ i ∈ (Finset.univ : Finset a),
          hM.isHermitian.eigenvalues i * (B' i i).re := htrace
    _ ≤ (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^ (1 / p) *
          (∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q) ^ (1 / q) := hholder
    _ = psdSchattenPNorm M hM ⟨p, hpq.pos⟩ *
          (∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q) ^ (1 / q) := by
            rw [hMnorm]
    _ ≤ psdSchattenPNorm M hM ⟨p, hpq.pos⟩ * 1 :=
          mul_le_mul_of_nonneg_left hBnorm_le
            (psdSchattenPNorm_nonneg M hM ⟨p, hpq.pos⟩)
    _ = psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by rw [mul_one]

/-- Dual `q`-unit-ball criterion for PSD Schatten expressions.

If a positive matrix pairs against every PSD test matrix no larger than that
test matrix's `p`-Schatten expression, then its `q`-power trace is at most one.
The proof tests the bound on `B^(q-1)`, so this is the reverse direction needed
to turn trace-pairing estimates into the rotated-adjoint `q`-ball contraction
in the sandwiched Renyi DPI route. -/
theorem psdTracePower_le_one_of_trace_mul_le_psdSchattenPNorm
    {B : CMatrix a} (hB : B.PosSemidef) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hbound : ∀ M : CMatrix a, ∀ hM : M.PosSemidef,
      ((M * B).trace).re ≤ psdSchattenPNorm M hM ⟨p, hpq.pos⟩) :
    psdTracePower B hB q ≤ 1 := by
  classical
  let S : ℝ := psdTracePower B hB q
  let M : CMatrix a := CFC.rpow B (q - 1)
  have hM : M.PosSemidef := by
    simpa [M] using cMatrix_rpow_posSemidef (A := B) (s := q - 1) hB
  have hp_pos : 0 < p := hpq.pos
  have hp_nonneg : 0 ≤ p := le_of_lt hp_pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_sub_pos : 0 < q - 1 := hpq.symm.sub_one_pos
  have hq_sub_nonneg : 0 ≤ q - 1 := le_of_lt hq_sub_pos
  have hS_nonneg : 0 ≤ S := by
    simpa [S] using psdTracePower_nonneg B hB q
  have htrace_eq : ((M * B).trace).re = S := by
    let U : Matrix.unitaryGroup a ℂ := hB.isHermitian.eigenvectorUnitary
    let d : a → ℝ := fun i => hB.isHermitian.eigenvalues i
    have hMdiag :
        M =
          (U : CMatrix a) *
            Matrix.diagonal (fun i => ((d i ^ (q - 1) : ℝ) : ℂ)) *
              star (U : CMatrix a) := by
      simpa [M, U, d] using cMatrix_rpow_eq_eigenbasis_diagonal hB (q - 1)
    have hBdiag :
        B =
          (U : CMatrix a) *
            Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) *
              star (U : CMatrix a) := by
      have hspec := hB.isHermitian.spectral_theorem
      -- 4.34: `spectral_theorem` now states the diagonal with
      -- `RCLike.ofReal ∘ eigenvalues`; the composition is rfl-equal to the
      -- pointwise coercion used here.
      rw [show (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) =
            (fun i => ((hB.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
      simpa [U, d, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
        using hspec
    have hterm : ∀ i, d i ^ (q - 1) * d i = d i ^ q := by
      intro i
      have hd_nonneg : 0 ≤ d i := hB.eigenvalues_nonneg i
      by_cases hzero : d i = 0
      · simp [hzero, Real.zero_rpow (ne_of_gt hq_sub_pos),
          Real.zero_rpow (ne_of_gt hq_pos)]
      · have hd_pos : 0 < d i := lt_of_le_of_ne hd_nonneg (Ne.symm hzero)
        calc
          d i ^ (q - 1) * d i =
              d i ^ (q - 1) * d i ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = d i ^ ((q - 1) + 1) := by
                rw [← Real.rpow_add hd_pos]
          _ = d i ^ q := by ring_nf
    calc
      ((M * B).trace).re =
          ((((U : CMatrix a) *
                Matrix.diagonal (fun i => ((d i ^ (q - 1) : ℝ) : ℂ)) *
                  star (U : CMatrix a)) *
              ((U : CMatrix a) *
                Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) *
                  star (U : CMatrix a))).trace).re := by
            rw [hMdiag, hBdiag]
      _ = ∑ i, d i ^ (q - 1) * d i := by
            simpa using
              trace_mul_unitary_conj_diagonal_ofReal_re
                U (fun i => d i ^ (q - 1)) d
      _ = ∑ i, d i ^ q := by
            exact Finset.sum_congr rfl fun i _ => hterm i
      _ = S := by
            simpa [S, d] using (psdTracePower_eq_sum_eigenvalues_rpow B hB q).symm
  have hM_power : psdTracePower M hM p = S := by
    have hmul : (q - 1) * p = q := hpq.symm.sub_one_mul_conj
    have hpow : CFC.rpow M p = CFC.rpow B q := by
      simpa [M] using
        cMatrix_rpow_rpow_of_nonneg hB hq_sub_nonneg hp_nonneg hmul
    calc
      psdTracePower M hM p = (CFC.rpow M p).trace.re := rfl
      _ = (CFC.rpow B q).trace.re := by rw [hpow]
      _ = S := rfl
  have hS_le_norm : S ≤ psdSchattenPNorm M hM ⟨p, hp_pos⟩ := by
    simpa [htrace_eq] using hbound M hM
  have hM_trace_re : (CFC.rpow M p).trace.re = S := by
    change psdTracePower M hM p = S
    exact hM_power
  have hM_pow_trace_re : (trace (M ^ p)).re = S := by
    simpa using hM_trace_re
  have hS_le_rpow : S ≤ S ^ p⁻¹ := by
    simpa [psdSchattenPNorm, Internal.psdSchattenExpression,
      hM_pow_trace_re, one_div] using hS_le_norm
  by_contra hnot
  have hS_gt_one : 1 < S := lt_of_not_ge hnot
  have hS_pow_le : S ^ p ≤ S := by
    have hle := (Real.le_rpow_inv_iff_of_pos hS_nonneg hS_nonneg hp_pos).mp
      hS_le_rpow
    simpa using hle
  have hS_lt_pow : S < S ^ p :=
    Real.self_lt_rpow_of_one_lt hS_gt_one hpq.lt
  linarith

/-- PSD `q`-unit-ball trace values paired with a fixed PSD matrix. -/
def psdTraceHolderUnitBallValueSet (M : CMatrix a) (q : ℝ) : Set ℝ :=
  {x | ∃ B : CMatrix a, ∃ hB : B.PosSemidef,
    psdTracePower B hB q ≤ 1 ∧ x = ((M * B).trace).re}

/-- Finite-dimensional PSD trace Holder variational formula over the PSD
`q`-unit ball.  This is the matrix core behind the `p ≥ 1` side of
Tomamichel's Schatten Holder variational lemma. -/
theorem psdTraceHolderUnitBall_isGreatest
    {M : CMatrix a} (hM : M.PosSemidef) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    IsGreatest (psdTraceHolderUnitBallValueSet M q)
      (psdSchattenPNorm M hM ⟨p, hpq.pos⟩) := by
  classical
  constructor
  · let U : Matrix.unitaryGroup a ℂ := hM.isHermitian.eigenvectorUnitary
    let f : a → ℝ≥0 := fun i => ⟨hM.isHermitian.eigenvalues i, hM.eigenvalues_nonneg i⟩
    rcases (NNReal.isGreatest_Lp (s := (Finset.univ : Finset a)) f hpq).1 with
      ⟨g, hg, hval⟩
    let d : a → ℝ := fun i => (g i : ℝ)
    let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
    have hd : ∀ i, 0 ≤ d i := fun i => (g i).2
    have hD : D.PosSemidef := by
      dsimp [D, d]
      exact Matrix.PosSemidef.diagonal (d := fun i => ((g i : ℝ) : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ ((g i : ℝ) : ℂ)
        exact_mod_cast (g i).2)
    let B : CMatrix a := (U : CMatrix a) * D * star (U : CMatrix a)
    have hB : B.PosSemidef := by
      -- 4.34: `mul_mul_conjTranspose_same` now states its result with `ᴴ`.
      simpa [B, Matrix.star_eq_conjTranspose] using
        hD.mul_mul_conjTranspose_same (U : CMatrix a)
    have hUBU : star (U : CMatrix a) * B * (U : CMatrix a) = D := by
      have hUU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
        Unitary.coe_star_mul_self U
      calc
        star (U : CMatrix a) * B * (U : CMatrix a)
            = (star (U : CMatrix a) * (U : CMatrix a)) * D *
                (star (U : CMatrix a) * (U : CMatrix a)) := by
                dsimp [B]
                noncomm_ring
        _ = D := by simp [hUU]
    have hBpower_eq_Dpower :
        psdTracePower B hB q = psdTracePower D hD q := by
      rw [psdTracePower, psdTracePower]
      have htrace :
          (CFC.rpow D q).trace.re = (CFC.rpow B q).trace.re := by
        rw [← hUBU]
        rw [cMatrix_rpow_unitary_conj hB U (le_of_lt hpq.symm.pos)]
        rw [Matrix.trace_mul_cycle]
        simp
      exact htrace.symm
    have hDpower :
        psdTracePower D hD q = ∑ i, d i ^ q := by
      dsimp [D]
      simpa [d] using psdTracePower_diagonal_ofReal (a := a) d hd q
    have hgNN : ∑ i ∈ (Finset.univ : Finset a), g i ^ q ≤ 1 := by
      simpa using hg
    have hgR : (∑ i ∈ (Finset.univ : Finset a), d i ^ q) ≤ 1 := by
      have hgR0 :
          ((∑ i ∈ (Finset.univ : Finset a), g i ^ q : ℝ≥0) : ℝ) ≤ (1 : ℝ) := by
        exact_mod_cast hgNN
      simpa [d] using hgR0
    have hBq : psdTracePower B hB q ≤ 1 := by
      rw [hBpower_eq_Dpower, hDpower]
      simpa using hgR
    have htraceB :
        ((M * B).trace).re = ∑ i ∈ (Finset.univ : Finset a),
          hM.isHermitian.eigenvalues i * d i := by
      rw [posSemidef_trace_mul_eq_eigenvalue_conjugate_diag_sum
        (M := M) (B := B) hM]
      change (∑ i, hM.isHermitian.eigenvalues i *
          ((star (U : CMatrix a) * B * (U : CMatrix a)) i i).re) =
        ∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i * d i
      rw [hUBU]
      simp [D]
    have hvalR :
        (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i * d i) =
          psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by
      have hval_coe := congrArg (fun x : ℝ≥0 => (x : ℝ)) hval
      have hvalR0 :
          (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i * d i) =
            (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^
              (1 / p) := by
        -- 4.34: the ℝ≥0→ℝ coe simp lemmas no longer rewrite these summands.
        -- NNReal's `*`/`rpow` are subtype-pointwise, so the per-summand
        -- bridges are definitional; the sum-level coercions are pulled out
        -- explicitly instead.
        have hmul : ∀ i : a, hM.isHermitian.eigenvalues i * d i =
            ((f i * g i : ℝ≥0) : ℝ) := fun i => rfl
        have hrp : ∀ i : a, hM.isHermitian.eigenvalues i ^ p =
            ((f i ^ p : ℝ≥0) : ℝ) := fun i => rfl
        rw [Finset.sum_congr rfl (fun i _ => hmul i),
          Finset.sum_congr rfl (fun i _ => hrp i),
          ← NNReal.coe_sum, ← NNReal.coe_sum, ← NNReal.coe_rpow]
        exact hval_coe

      calc
        (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i * d i)
            = (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^
                (1 / p) := hvalR0
        _ = psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by
            -- 4.34: local rfl unfold instead of `rw [psdSchattenPNorm, ...]`.
            have he : psdSchattenPNorm M hM ⟨p, hpq.pos⟩ =
                Real.rpow (psdTracePower M hM p) (1 / p) := rfl
            rw [he, psdTracePower_eq_sum_eigenvalues_rpow]

            simp
    refine ⟨B, hB, hBq, ?_⟩
    rw [htraceB, hvalR]
  · intro x hx
    rcases hx with ⟨B, hB, hBq, rfl⟩
    exact posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
      (M := M) (B := B) hM hB hpq (le_of_lt hpq.symm.lt) hBq

/-- To prove a PSD Schatten `p`-norm bound from the Holder variational formula,
it suffices to bound every normalized PSD `q`-unit-ball trace pairing.

This is the reusable variational handoff needed by the sandwiched-Renyi DPI
route: the channel-specific work can focus on transporting arbitrary positive
dual witnesses through the Heisenberg adjoint. -/
theorem psdSchattenPNorm_le_of_traceHolderUnitBall_le
    {b : Type v} [Fintype b] [DecidableEq b]
    {M : CMatrix a} {N : CMatrix b} (hM : M.PosSemidef) (hN : N.PosSemidef)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hbound : ∀ B : CMatrix a, ∀ hB : B.PosSemidef,
      psdTracePower B hB q ≤ 1 →
        ((M * B).trace).re ≤ psdSchattenPNorm N hN ⟨p, hpq.pos⟩) :
    psdSchattenPNorm M hM ⟨p, hpq.pos⟩ ≤
      psdSchattenPNorm N hN ⟨p, hpq.pos⟩ := by
  rcases (psdTraceHolderUnitBall_isGreatest hM hpq).1 with ⟨B, hB, hBq, hval⟩
  rw [hval]
  exact hbound B hB hBq

/-- A PSD Schatten `p`-norm inequality implies the matching `p`-power trace
inequality when both power traces are strictly positive. -/
theorem psdTracePower_le_of_psdSchattenPNorm_le
    {b : Type v} [Fintype b] [DecidableEq b]
    {M : CMatrix a} {N : CMatrix b} (hM : M.PosSemidef) (hN : N.PosSemidef)
    {p : ℝ} (hp : 0 < p)
    (hMpos : 0 < psdTracePower M hM p)
    (hNpos : 0 < psdTracePower N hN p)
    (hnorm : psdSchattenPNorm M hM ⟨p, hp⟩ ≤ psdSchattenPNorm N hN ⟨p, hp⟩) :
    psdTracePower M hM p ≤ psdTracePower N hN p := by
  -- 4.34: local rfl unfolds instead of `rw [psdSchattenPNorm, ...] at hnorm`.
  have heM : psdSchattenPNorm M hM ⟨p, hp⟩ =
      Real.rpow (psdTracePower M hM p) (1 / p) := rfl
  have heN : psdSchattenPNorm N hN ⟨p, hp⟩ =
      Real.rpow (psdTracePower N hN p) (1 / p) := rfl
  rw [heM, heN] at hnorm
  exact (Real.rpow_le_rpow_iff (le_of_lt hMpos) (le_of_lt hNpos)
    (one_div_pos.2 hp)).mp hnorm

end

end QIT
end


