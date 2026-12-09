-- Prove2me | solution 1 for UnitalMIP.proposition_3_8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-09T00:08:41.680381+00:00
-- url     : https://prove2.me/submissions/170eefad-cbfa-4491-9326-a28ce69b29e6

import Mathlib
import Definitions.hex_43.hex_90.Def_UnitalMIP_canonicalState
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
import Theorems.hex_29.hex_f5.Thm_UnitalMIP_proposition_2_28
open scoped Matrix

/- BEGIN ../m2/w_m2/LU.lean -/

open scoped Matrix Kronecker

namespace UnitalMIP

/-- The Kronecker product of two unitary matrices is unitary. -/
lemma kronecker_mem_unitaryGroup
    {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ)
    (hUA : UA ∈ Matrix.unitaryGroup dA ℂ) (hUB : UB ∈ Matrix.unitaryGroup dB ℂ) :
    Matrix.kronecker UA UB ∈ Matrix.unitaryGroup (dA × dB) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hUA hUB ⊢
  rw [Matrix.star_eq_conjTranspose] at hUA hUB
  change (UA ⊗ₖ UB) * star (UA ⊗ₖ UB) = 1
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hUA, hUB, Matrix.one_kronecker_one]

/-- Conjugating by a unitary and then by another unitary is conjugation by their product. -/
lemma unitary_conj_conj
    {d : Type} [Fintype d] [DecidableEq d]
    (V W M : Matrix d d ℂ) :
    V * (W * M * Wᴴ) * Vᴴ = (V * W) * M * (V * W)ᴴ := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Undoing unitary conjugation by its adjoint. -/
lemma unitary_conj_inv
    {d : Type} [Fintype d] [DecidableEq d]
    (W M : Matrix d d ℂ) (hW : W ∈ Matrix.unitaryGroup d ℂ) :
    Wᴴ * (W * M * Wᴴ) * (Wᴴ)ᴴ = M := by
  have hW' : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    Wᴴ * (W * M * Wᴴ) * W = (Wᴴ * W) * M * (Wᴴ * W) := by
      simp only [Matrix.mul_assoc]
    _ = M := by rw [hW']; simp

lemma isLUEquiv_refl (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    IsLUEquiv ψ ψ := by
  refine ⟨1, one_mem _, 1, one_mem _, ?_⟩
  change (1 ⊗ₖ 1) * ψ * (1 ⊗ₖ 1)ᴴ = ψ
  rw [Matrix.one_kronecker_one]
  simp

lemma isLUEquiv_symm {ψ φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : IsLUEquiv ψ φ) : IsLUEquiv φ ψ := by
  rcases h with ⟨UA, hUA, UB, hUB, hψφ⟩
  have hUA' : UAᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hUA
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hUA
  have hUB' : UBᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hUB
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hUB
  refine ⟨UAᴴ, hUA', UBᴴ, hUB', ?_⟩
  have hW : Matrix.kronecker UA UB ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    kronecker_mem_unitaryGroup UA UB hUA hUB
  rw [← hψφ]
  change (UAᴴ ⊗ₖ UBᴴ) * ((UA ⊗ₖ UB) * ψ * (UA ⊗ₖ UB)ᴴ) * (UAᴴ ⊗ₖ UBᴴ)ᴴ = ψ
  rw [← Matrix.conjTranspose_kronecker]
  exact unitary_conj_inv (Matrix.kronecker UA UB) ψ hW

lemma isLUEquiv_trans {ψ φ χ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hψφ : IsLUEquiv ψ φ) (hφχ : IsLUEquiv φ χ) : IsLUEquiv ψ χ := by
  rcases hψφ with ⟨UA, hUA, UB, hUB, hψφ⟩
  rcases hφχ with ⟨VA, hVA, VB, hVB, hφχ⟩
  refine ⟨VA * UA, mul_mem hVA hUA, VB * UB, mul_mem hVB hUB, ?_⟩
  rw [← hφχ, ← hψφ]
  change ((VA * UA) ⊗ₖ (VB * UB)) * ψ * ((VA * UA) ⊗ₖ (VB * UB))ᴴ =
    (VA ⊗ₖ VB) * ((UA ⊗ₖ UB) * ψ * (UA ⊗ₖ UB)ᴴ) * (VA ⊗ₖ VB)ᴴ
  rw [Matrix.mul_kronecker_mul]
  exact (unitary_conj_conj (Matrix.kronecker VA VB) (Matrix.kronecker UA UB) ψ).symm

/-- The forward equation in `IsLUEquiv` can also be read with the adjoint unitaries. -/
lemma IsLUEquiv.eq_conjTranspose_mul_mul {ψ φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : IsLUEquiv ψ φ) :
    ∃ UA ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ UB ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      ψ = Matrix.kronecker UA UB * φ * (Matrix.kronecker UA UB)ᴴ := by
  rcases isLUEquiv_symm h with ⟨UA, hUA, UB, hUB, hφψ⟩
  exact ⟨UA, hUA, UB, hUB, hφψ.symm⟩

end UnitalMIP
/- END ../m2/w_m2/LU.lean -/

/- BEGIN ../m2/w_m2/Boundary.lean -/

open scoped Matrix BigOperators

namespace UnitalMIP

/-- Coefficients of `PsiBoundary lam` in the platform's Pauli-label convention. -/
def boundaryCoeff (lam : ℝ) : Fin 2 × Fin 2 → ℝ := fun s => if s.1 = 0 then 1 else lam

@[simp] lemma boundaryCoeff_zero_zero (lam : ℝ) : boundaryCoeff lam (0, 0) = 1 := by
  simp [boundaryCoeff]
@[simp] lemma boundaryCoeff_one_zero (lam : ℝ) : boundaryCoeff lam (1, 0) = lam := by
  simp [boundaryCoeff]
@[simp] lemma boundaryCoeff_zero_one (lam : ℝ) : boundaryCoeff lam (0, 1) = 1 := by
  simp [boundaryCoeff]
@[simp] lemma boundaryCoeff_one_one (lam : ℝ) : boundaryCoeff lam (1, 1) = lam := by
  simp [boundaryCoeff]

/-- Exact expansion of the boundary operator as a canonical Pauli-diagonal state. -/
lemma canonicalState_boundaryCoeff (lam : ℝ) :
    canonicalState (boundaryCoeff lam) = PsiBoundary lam := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    norm_num [canonicalState, boundaryCoeff, PsiBoundary, pauli, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kronecker, Matrix.kroneckerMap, Matrix.of_apply] <;> ring

end UnitalMIP
/- END ../m2/w_m2/Boundary.lean -/

/- BEGIN ../m2/w_m2/NormalForAssembly.lean -/

open scoped Matrix ComplexConjugate

namespace UnitalMIP

noncomputable def corr (a b c : ℝ) : Fin 2 × Fin 2 → ℝ := fun s =>
  if s = (1, 0) then a else if s = (0, 1) then b else if s = (1, 1) then c else 1

noncomputable def canonicalABC (a b c : ℝ) := canonicalState (corr a b c)

noncomputable def mX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
noncomputable def mZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
noncomputable def mH : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℂ))⁻¹ • !![1, 1; 1, -1]
noncomputable def mT : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℂ))⁻¹ • !![1, -Complex.I; -Complex.I, 1]

lemma mX_unitary : mX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mX, Matrix.mul_apply, Fin.sum_univ_succ]

lemma mZ_unitary : mZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mZ, Matrix.mul_apply, Fin.sum_univ_succ]

lemma sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))

lemma sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

lemma sqrt_two_pow_four : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  calc
    (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
    _ = 4 := by rw [sqrt_two_sq]; norm_num

lemma sqrt_two_mul : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
  rw [← pow_two, sqrt_two_sq]

lemma mH_unitary : mH ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mH, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp [sqrt_two_ne_zero] <;> ring_nf <;> norm_num [sqrt_two_sq]

lemma mT_unitary : mT ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mT, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;>
    field_simp [sqrt_two_ne_zero] <;> ring_nf <;> norm_num [sqrt_two_sq]

lemma conj_mT_unitary : mT.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mT, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;>
    field_simp [sqrt_two_ne_zero] <;> ring_nf <;> norm_num [sqrt_two_sq, sqrt_two_pow_four] <;> ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma canonicalABC_signZ (a b c : ℝ) :
    Matrix.kronecker mZ 1 * canonicalABC a b c * (Matrix.kronecker mZ 1)ᴴ =
      canonicalABC (-a) b (-c) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [canonicalABC, corr, canonicalState, mZ, pauli, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;> ring


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma canonicalABC_signX (a b c : ℝ) :
    Matrix.kronecker mX 1 * canonicalABC a b c * (Matrix.kronecker mX 1)ᴴ =
      canonicalABC a (-b) (-c) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [canonicalABC, corr, canonicalState, mX, pauli, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;> ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma canonicalABC_swapXZ (a b c : ℝ) :
    Matrix.kronecker mH mH * canonicalABC a b c * (Matrix.kronecker mH mH)ᴴ =
      canonicalABC b a c := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [canonicalABC, corr, canonicalState, mH, pauli, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;> field_simp [sqrt_two_ne_zero] <;> (try ring_nf) <;>
    norm_num [sqrt_two_sq, sqrt_two_pow_four] <;> ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma canonicalABC_swapZY (a b c : ℝ) :
    Matrix.kronecker mT (mT.map (starRingEnd ℂ)) * canonicalABC a b c *
        (Matrix.kronecker mT (mT.map (starRingEnd ℂ)))ᴴ =
      canonicalABC a c b := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [canonicalABC, corr, canonicalState, mT, pauli, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;> field_simp [sqrt_two_ne_zero] <;> (try ring_nf) <;>
    norm_num [sqrt_two_sq, sqrt_two_pow_four] <;> ring

lemma canonicalABC_boundary (lam : ℝ) : canonicalABC lam 1 lam = PsiBoundary lam := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [canonicalABC, corr, canonicalState, PsiBoundary, pauli, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;> ring

end UnitalMIP
/- END ../m2/w_m2/NormalForAssembly.lean -/

/- BEGIN ../m2/w_m2/SeparabilityForAssembly.lean -/

open scoped Matrix ComplexOrder BigOperators

namespace UnitalMIP

open QAlgorithms QAlgorithms.Entanglement

/-- Partial transpose preserves positive-semidefiniteness of separable positive operators. -/
lemma posSemidef_partialTransposeFirst_of_isSeparablePositive
    {I J : Type*} [Fintype I] [Fintype J]
    {X : Matrix (I × J) (I × J) ℂ}
    (hX : IsSeparablePositive X) : (partialTransposeFirst X).PosSemidef := by
  obtain ⟨q, w, A, B, hw, hAB, rfl⟩ := hX
  have hpt : partialTransposeFirst (∑ j, (w j : ℂ) • Matrix.kronecker (A j) (B j)) =
      ∑ j, (w j : ℂ) • Matrix.kronecker (A j)ᵀ (B j) := by
    ext p r
    simp [partialTransposeFirst, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [hpt]
  apply Matrix.posSemidef_sum
  intro j hj
  exact (((hAB j).1.1.transpose).kronecker (hAB j).2.1).smul
    (Complex.zero_le_real.mpr (hw j))

/-- The PPT criterion for the platform's separable density matrices. -/
lemma posSemidef_partialTransposeFirst_of_isSeparableDensity
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {X : Matrix (I × J) (I × J) ℂ}
    (hX : IsSeparableDensity X) : (partialTransposeFirst X).PosSemidef := by
  obtain ⟨q, w, A, B, hw, hsum, hAB, hX⟩ := hX
  exact posSemidef_partialTransposeFirst_of_isSeparablePositive
    ⟨q, w, A, B, hw, hAB, hX⟩

/-- A diagonal computational-basis projector is a density matrix. -/
lemma isDensityMatrix_single (i : Fin 2) :
    IsDensityMatrix (Matrix.single i i (1 : ℂ)) := by
  constructor
  · rw [Matrix.single_eq_single_vecMulVec_single]
    convert Matrix.posSemidef_vecMulVec_self_star (Pi.single i (1 : ℂ)) using 1
    ext a b
    simp [Matrix.vecMulVec_apply, Pi.single_apply]
  · simp [Matrix.trace]

/-- `PsiBoundary 0` is an equal mixture of `|00⟩⟨00|` and `|11⟩⟨11|`. -/
lemma isSeparableDensity_psiBoundary_zero :
    IsSeparableDensity (PsiBoundary 0) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j => Matrix.single j j 1
  refine ⟨2, fun _ => 1 / 2, A, A, ?_, ?_, ?_, ?_⟩
  · intro j
    norm_num
  · simp
  · intro j
    exact ⟨isDensityMatrix_single j, isDensityMatrix_single j⟩
  · ext p q
    fin_cases p <;> fin_cases q <;> simp [PsiBoundary, A, Fin.sum_univ_two]

/-- For positive `lam`, `PsiBoundary lam` fails the PPT criterion. -/
lemma not_isSeparableDensity_psiBoundary_of_pos {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSeparableDensity (PsiBoundary lam) := by
  intro hsep
  have hpsd := posSemidef_partialTransposeFirst_of_isSeparableDensity hsep
  let v : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  have hneg : star v ⬝ᵥ (partialTransposeFirst (PsiBoundary lam) *ᵥ v) = -(lam : ℂ) := by
    simp [dotProduct, Matrix.mulVec, v, partialTransposeFirst, PsiBoundary,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [hneg] at hquad
  have : 0 ≤ -lam := by exact_mod_cast hquad
  linarith

end UnitalMIP


namespace UnitalMIP

open QAlgorithms QAlgorithms.Entanglement

/-- Local conjugation distributes over a Kronecker product. -/
lemma local_conjugate_kronecker (UA UB A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kronecker UA UB * Matrix.kronecker A B * (Matrix.kronecker UA UB)ᴴ =
      Matrix.kronecker (UA * A * UAᴴ) (UB * B * UBᴴ) := by
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker]
  rw [← Matrix.mul_kronecker_mul UA A UB B]
  rw [← Matrix.mul_kronecker_mul (UA * A) UAᴴ (UB * B) UBᴴ]

/-- Splitting of unitarity into the convention using conjugate transpose. -/
lemma conjTranspose_mul_self_of_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : Uᴴ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using hU.1

/-- Conjugation by a local unitary preserves density matrices factorwise. -/
lemma isDensityMatrix_local_conjugate {U A : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hA : IsDensityMatrix A) :
    IsDensityMatrix (U * A * Uᴴ) := by
  refine ⟨hA.1.mul_mul_conjTranspose_same U, ?_⟩
  calc
    (U * A * Uᴴ).trace = (Uᴴ * U * A).trace := Matrix.trace_mul_cycle U A Uᴴ
    _ = A.trace := by rw [conjTranspose_mul_self_of_mem_unitaryGroup hU, Matrix.one_mul]
    _ = 1 := hA.2

/-- A local-unitary conjugation of a separable density is separable. -/
lemma isSeparableDensity_local_conjugate
    {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (UA UB : Matrix (Fin 2) (Fin 2) ℂ)
    (hUA : UA ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hUB : UB ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hX : IsSeparableDensity X) :
    IsSeparableDensity (Matrix.kronecker UA UB * X * (Matrix.kronecker UA UB)ᴴ) := by
  obtain ⟨q, w, A, B, hw, hsum, hAB, hdecomp⟩ := hX
  refine ⟨q, w, fun j => UA * A j * UAᴴ, fun j => UB * B j * UBᴴ,
    hw, hsum, ?_, ?_⟩
  · intro j
    exact ⟨isDensityMatrix_local_conjugate hUA (hAB j).1,
      isDensityMatrix_local_conjugate hUB (hAB j).2⟩
  · rw [hdecomp]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      local_conjugate_kronecker]

/-- The forward transport of separability along `IsLUEquiv`. -/
lemma isSeparableDensity_of_isLUEquiv {ψ φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : IsLUEquiv ψ φ) (hψ : IsSeparableDensity ψ) : IsSeparableDensity φ := by
  obtain ⟨UA, hUA, UB, hUB, heq⟩ := h
  rw [← heq]
  exact isSeparableDensity_local_conjugate UA UB hUA hUB hψ

/-- `IsLUEquiv` is symmetric. -/
lemma isLUEquiv_symm_sep {ψ φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : IsLUEquiv ψ φ) : IsLUEquiv φ ψ := by
  obtain ⟨UA, hUA, UB, hUB, heq⟩ := h
  let K := Matrix.kronecker UA UB
  have hK : Kᴴ * K = 1 := by
    dsimp [K]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      conjTranspose_mul_self_of_mem_unitaryGroup hUA,
      conjTranspose_mul_self_of_mem_unitaryGroup hUB, Matrix.one_kronecker_one]
  refine ⟨UAᴴ, Unitary.star_mem hUA, UBᴴ, Unitary.star_mem hUB, ?_⟩
  simp only [Matrix.kronecker]
  rw [← Matrix.conjTranspose_kronecker]
  change Kᴴ * φ * (Kᴴ)ᴴ = ψ
  rw [Matrix.conjTranspose_conjTranspose, ← heq]
  calc
    Kᴴ * (K * ψ * Kᴴ) * K = (Kᴴ * K) * ψ * (Kᴴ * K) := by noncomm_ring
    _ = ψ := by rw [hK, Matrix.one_mul, Matrix.mul_one]

/-- Local-unitary equivalence preserves separability in both directions. -/
lemma isSeparableDensity_iff_of_isLUEquiv
    {ψ φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (h : IsLUEquiv ψ φ) :
    IsSeparableDensity ψ ↔ IsSeparableDensity φ :=
  ⟨isSeparableDensity_of_isLUEquiv h, isSeparableDensity_of_isLUEquiv (isLUEquiv_symm_sep h)⟩

/-- The separability conclusion of Proposition 3.8 for a state LU-equivalent to a boundary state. -/
lemma isSeparableDensity_iff_eq_zero_of_isLUEquiv_psiBoundary
    {ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (h : IsLUEquiv ψ (PsiBoundary lam)) :
    IsSeparableDensity ψ ↔ lam = 0 := by
  rw [isSeparableDensity_iff_of_isLUEquiv h]
  constructor
  · intro hsep
    by_contra hne
    have hpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hne)
    exact not_isSeparableDensity_psiBoundary_of_pos hpos hsep
  · rintro rfl
    exact isSeparableDensity_psiBoundary_zero

end UnitalMIP

/-- The second conjunct of Proposition 3.8, with the same binder shape as the target. -/
lemma proposition_3_8_separability_part
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → UnitalMIP.IsLUEquiv ψ (UnitalMIP.PsiBoundary lam) →
      (QAlgorithms.Entanglement.IsSeparableDensity ψ ↔ lam = 0) := by
  intro lam hlam0 _ hlu
  exact UnitalMIP.isSeparableDensity_iff_eq_zero_of_isLUEquiv_psiBoundary hlam0 hlu
/- END ../m2/w_m2/SeparabilityForAssembly.lean -/

/- BEGIN ../m2/w_m2/Assembly.lean -/

open scoped Matrix ComplexOrder

namespace UnitalMIP

/-- The part of Proposition 2.28 needed by Proposition 3.8. -/
lemma canonical_data_of_proposition_2_28
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hψ : QAlgorithms.IsDensityMatrix ψ) (hmm : HasMaxMixedMarginals ψ) (h1 : rhoMax ψ = 1) :
    ∃ lam : Fin 2 × Fin 2 → ℝ,
      lam 0 = 1 ∧ IsLUEquiv ψ (canonicalState lam) ∧
      max (max |lam (1, 0)| |lam (0, 1)|) |lam (1, 1)| = 1 ∧
      (canonicalState lam).PosSemidef := by
  rcases proposition_2_28 ψ hψ hmm with
    ⟨UA, hUA, UB, hUB, lam, h0, heq, htrace, hcorr, hrho, hval⟩
  refine ⟨lam, h0, ⟨UA, hUA, UB, hUB, heq⟩, hrho.symm.trans h1, ?_⟩
  rw [← heq]
  exact hψ.1.mul_mul_conjTranspose_same _

/-- Assemble Proposition 3.8 from the Bell/Clifford canonical-state classification. -/
theorem solution_of_canonical_classification
    (hclass : ∀ lam : Fin 2 × Fin 2 → ℝ, lam 0 = 1 →
      max (max |lam (1, 0)| |lam (0, 1)|) |lam (1, 1)| = 1 →
      (canonicalState lam).PosSemidef →
      ∃ mu : ℝ, 0 ≤ mu ∧ mu ≤ 1 ∧ IsLUEquiv (canonicalState lam) (PsiBoundary mu))
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hψ : QAlgorithms.IsDensityMatrix ψ) (hmm : HasMaxMixedMarginals ψ) (h1 : rhoMax ψ = 1) :
    (∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ IsLUEquiv ψ (PsiBoundary lam)) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → IsLUEquiv ψ (PsiBoundary lam) →
        (QAlgorithms.Entanglement.IsSeparableDensity ψ ↔ lam = 0) := by
  rcases canonical_data_of_proposition_2_28 ψ hψ hmm h1 with
    ⟨coeff, hcoeff0, hlu, hmax, hpos⟩
  rcases hclass coeff hcoeff0 hmax hpos with ⟨mu, hmu0, hmu1, hcanonical⟩
  exact ⟨⟨mu, hmu0, hmu1, isLUEquiv_trans hlu hcanonical⟩,
    proposition_3_8_separability_part ψ⟩

end UnitalMIP

/- END ../m2/w_m2/Assembly.lean -/

/- BEGIN ../m2/w_m2/Bridge.lean -/

open scoped Matrix ComplexOrder

namespace UnitalMIP

lemma canonicalState_eq_canonicalABC (lam : Fin 2 × Fin 2 → ℝ) (h0 : lam 0 = 1) :
    canonicalState lam =
      canonicalABC (lam (1, 0)) (lam (0, 1)) (lam (1, 1)) := by
  unfold canonicalABC
  congr 1
  funext s
  rcases s with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [corr] at h0 ⊢ <;> omega

/-- A three-real-parameter classifier is sufficient for the general assembly contract. -/
theorem solution_of_ABC_classification
    (hclass : ∀ a b c : ℝ, max (max |a| |b|) |c| = 1 →
      (canonicalABC a b c).PosSemidef →
      ∃ mu : ℝ, 0 ≤ mu ∧ mu ≤ 1 ∧ IsLUEquiv (canonicalABC a b c) (PsiBoundary mu))
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hψ : QAlgorithms.IsDensityMatrix ψ) (hmm : HasMaxMixedMarginals ψ) (h1 : rhoMax ψ = 1) :
    (∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ IsLUEquiv ψ (PsiBoundary lam)) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → IsLUEquiv ψ (PsiBoundary lam) →
        (QAlgorithms.Entanglement.IsSeparableDensity ψ ↔ lam = 0) := by
  apply solution_of_canonical_classification (ψ := ψ) (hψ := hψ) (hmm := hmm) (h1 := h1)
  intro lam h0 hmax hpos
  rw [canonicalState_eq_canonicalABC lam h0] at hpos ⊢
  exact hclass _ _ _ hmax hpos

end UnitalMIP
/- END ../m2/w_m2/Bridge.lean -/

/- BEGIN ../m3/PSD.lean -/

open scoped Matrix ComplexConjugate ComplexOrder

namespace UnitalMIP

lemma canonicalABC_psd_ineqs {a b c : ℝ} (h : (canonicalABC a b c).PosSemidef) :
    0 ≤ 1 + b + a + c ∧ 0 ≤ 1 + b - a - c ∧
      0 ≤ 1 - b + a - c ∧ 0 ≤ 1 - b - a + c := by
  have h1 := h.re_dotProduct_nonneg (fun p : Fin 2 × Fin 2 =>
    if p = (0, 0) ∨ p = (1, 1) then 1 else 0)
  have h2 := h.re_dotProduct_nonneg (fun p : Fin 2 × Fin 2 =>
    if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0)
  have h3 := h.re_dotProduct_nonneg (fun p : Fin 2 × Fin 2 =>
    if p = (0, 1) ∨ p = (1, 0) then 1 else 0)
  have h4 := h.re_dotProduct_nonneg (fun p : Fin 2 × Fin 2 =>
    if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0)
  norm_num [canonicalABC, corr, canonicalState, pauli, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.kroneckerMap_apply,
    Matrix.mul_apply] at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩


lemma abc_boundary_cases {a b c : ℝ}
    (h1 : 0 ≤ 1 + b + a + c) (h2 : 0 ≤ 1 + b - a - c)
    (h3 : 0 ≤ 1 - b + a - c) (h4 : 0 ≤ 1 - b - a + c)
    (hm : max (max |a| |b|) |c| = 1) :
    (a = 1 ∧ c = b) ∨ (a = -1 ∧ c = -b) ∨
      (b = 1 ∧ c = a) ∨ (b = -1 ∧ c = -a) ∨
      (c = 1 ∧ b = a) ∨ (c = -1 ∧ b = -a) := by
  have hmag : |a| = 1 ∨ |b| = 1 ∨ |c| = 1 := by
    by_cases hc : |c| ≤ max |a| |b|
    · have hi := hm
      rw [max_eq_left hc] at hi
      by_cases hb : |b| ≤ |a|
      · left
        rw [max_eq_left hb] at hi
        exact hi
      · right; left
        rw [max_eq_right (le_of_not_ge hb)] at hi
        exact hi
    · right; right
      rw [max_eq_right (le_of_not_ge hc)] at hm
      exact hm
  rcases hmag with ha | hb | hc
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with rfl | rfl
    · left
      exact ⟨rfl, by linarith⟩
    · right; left
      exact ⟨rfl, by linarith⟩
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hb with rfl | rfl
    · right; right; left
      exact ⟨rfl, by linarith⟩
    · right; right; right; left
      exact ⟨rfl, by linarith⟩
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with rfl | rfl
    · right; right; right; right; left
      exact ⟨by linarith, by linarith⟩
    · right; right; right; right; right
      exact ⟨by linarith, by linarith⟩

end UnitalMIP
/- END ../m3/PSD.lean -/

/- BEGIN ../m3/LU.lean -/

open scoped Matrix ComplexConjugate ComplexOrder

namespace UnitalMIP

lemma IsLUEquiv.refl (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : IsLUEquiv ψ ψ := by
  refine ⟨1, one_mem _, 1, one_mem _, ?_⟩
  simp [Matrix.one_kronecker_one]

lemma IsLUEquiv.trans {ψ χ φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hψχ : IsLUEquiv ψ χ) (hχφ : IsLUEquiv χ φ) : IsLUEquiv ψ φ := by
  obtain ⟨UA, hUA, UB, hUB, h1⟩ := hψχ
  obtain ⟨VA, hVA, VB, hVB, h2⟩ := hχφ
  refine ⟨VA * UA, (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem hVA hUA,
    VB * UB, (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem hVB hUB, ?_⟩
  unfold Matrix.kronecker
  rw [Matrix.mul_kronecker_mul VA UA VB UB]
  rw [Matrix.conjTranspose_mul]
  calc
    (Matrix.kronecker VA VB * Matrix.kronecker UA UB) * ψ *
        ((Matrix.kronecker UA UB)ᴴ * (Matrix.kronecker VA VB)ᴴ) =
        Matrix.kronecker VA VB * (Matrix.kronecker UA UB * ψ *
          (Matrix.kronecker UA UB)ᴴ) * (Matrix.kronecker VA VB)ᴴ := by noncomm_ring
    _ = φ := by rw [h1]; exact h2

lemma canonicalABC_LU_signZ (a b c : ℝ) :
    IsLUEquiv (canonicalABC a b c) (canonicalABC (-a) b (-c)) := by
  exact ⟨mZ, mZ_unitary, 1, one_mem _, canonicalABC_signZ a b c⟩

lemma canonicalABC_LU_signX (a b c : ℝ) :
    IsLUEquiv (canonicalABC a b c) (canonicalABC a (-b) (-c)) := by
  exact ⟨mX, mX_unitary, 1, one_mem _, canonicalABC_signX a b c⟩

lemma canonicalABC_LU_swapXZ (a b c : ℝ) :
    IsLUEquiv (canonicalABC a b c) (canonicalABC b a c) := by
  exact ⟨mH, mH_unitary, mH, mH_unitary, canonicalABC_swapXZ a b c⟩

lemma canonicalABC_LU_swapZY (a b c : ℝ) :
    IsLUEquiv (canonicalABC a b c) (canonicalABC a c b) := by
  exact ⟨mT, mT_unitary, mT.map (starRingEnd ℂ), conj_mT_unitary, canonicalABC_swapZY a b c⟩

end UnitalMIP
/- END ../m3/LU.lean -/

/- BEGIN checked m3 Boundary.lean -/

open scoped Matrix ComplexConjugate ComplexOrder

namespace UnitalMIP

lemma canonicalABC_LU_abs_boundary {a : ℝ} (ha : |a| ≤ 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ IsLUEquiv (canonicalABC a 1 a) (PsiBoundary lam) := by
  refine ⟨|a|, abs_nonneg a, ha, ?_⟩
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h, ← canonicalABC_boundary]
    exact IsLUEquiv.refl _
  · have h' : a < 0 := lt_of_not_ge h
    rw [abs_of_neg h', ← canonicalABC_boundary]
    exact canonicalABC_LU_signZ a 1 a

set_option maxHeartbeats 1000000 in
lemma canonicalABC_LU_boundary {a b c : ℝ} (hpsd : (canonicalABC a b c).PosSemidef)
    (hm : max (max |a| |b|) |c| = 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ IsLUEquiv (canonicalABC a b c) (PsiBoundary lam) := by
  have ha : |a| ≤ 1 := calc
    |a| ≤ max |a| |b| := le_max_left _ _
    _ ≤ max (max |a| |b|) |c| := le_max_left _ _
    _ = 1 := hm
  have hb : |b| ≤ 1 := calc
    |b| ≤ max |a| |b| := le_max_right _ _
    _ ≤ max (max |a| |b|) |c| := le_max_left _ _
    _ = 1 := hm
  obtain ⟨h1, h2, h3, h4⟩ := canonicalABC_psd_ineqs hpsd
  rcases abc_boundary_cases h1 h2 h3 h4 hm with
    ⟨ha', hc'⟩ | ⟨ha', hc'⟩ | ⟨hb', hc'⟩ | ⟨hb', hc'⟩ | ⟨hc', hb'⟩ | ⟨hc', hb'⟩
  · subst a; subst c
    obtain ⟨l, hl0, hl1, hlu⟩ := canonicalABC_LU_abs_boundary hb
    exact ⟨l, hl0, hl1, (canonicalABC_LU_swapXZ 1 b b).trans hlu⟩
  · subst a; subst c
    obtain ⟨l, hl0, hl1, hlu⟩ := canonicalABC_LU_abs_boundary hb
    refine ⟨l, hl0, hl1, ?_⟩
    have hs : IsLUEquiv (canonicalABC (-1) b (-b)) (canonicalABC 1 b b) := by
      simpa only [neg_neg] using canonicalABC_LU_signZ (-1) b (-b)
    exact hs.trans ((canonicalABC_LU_swapXZ 1 b b).trans hlu)
  · subst b; subst c
    obtain ⟨l, hl0, hl1, hlu⟩ := canonicalABC_LU_abs_boundary ha
    exact ⟨l, hl0, hl1, hlu⟩
  · subst b; subst c
    obtain ⟨l, hl0, hl1, hlu⟩ := canonicalABC_LU_abs_boundary ha
    have hs : IsLUEquiv (canonicalABC a (-1) (-a)) (canonicalABC a 1 a) := by
      simpa only [neg_neg] using canonicalABC_LU_signX a (-1) (-a)
    exact ⟨l, hl0, hl1, hs.trans hlu⟩
  · subst c; subst b
    obtain ⟨l, hl0, hl1, hlu⟩ := canonicalABC_LU_abs_boundary ha
    exact ⟨l, hl0, hl1, (canonicalABC_LU_swapZY a a 1).trans hlu⟩
  · subst c; subst b
    obtain ⟨l, hl0, hl1, hlu⟩ := canonicalABC_LU_abs_boundary ha
    refine ⟨l, hl0, hl1, ?_⟩
    have hs : IsLUEquiv (canonicalABC a (-a) (-1)) (canonicalABC a a 1) := by
      simpa only [neg_neg] using canonicalABC_LU_signX a (-a) (-1)
    exact hs.trans ((canonicalABC_LU_swapZY a a 1).trans hlu)

end UnitalMIP

/- END checked m3 Boundary.lean -/

theorem solution (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hψ : QAlgorithms.IsDensityMatrix ψ) (hmm : UnitalMIP.HasMaxMixedMarginals ψ) (h1 : UnitalMIP.rhoMax ψ = 1) :
    (∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ UnitalMIP.IsLUEquiv ψ (UnitalMIP.PsiBoundary lam)) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → UnitalMIP.IsLUEquiv ψ (UnitalMIP.PsiBoundary lam) →
        (QAlgorithms.Entanglement.IsSeparableDensity ψ ↔ lam = 0) := by
  apply UnitalMIP.solution_of_ABC_classification (ψ := ψ) (hψ := hψ) (hmm := hmm) (h1 := h1)
  intro a b c hm hpsd
  exact UnitalMIP.canonicalABC_LU_boundary hpsd hm

