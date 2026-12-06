-- Prove2me | solution 1 for GlobalTheory.PtEx.mem_spanX_of_perp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:21.85812+00:00
-- url     : https://prove2.me/submissions/276a26ca-c4a0-4198-88ea-f33554101c66

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_8f.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DiagMemCongruencePairs
import Theorems.hex_56.hex_b2.Thm_GlobalTheory_PtEx_TF_mul_strict
import Theorems.hex_5d.hex_cf.Thm_GlobalTheory_SgGlob_Iota_eOf_mulVec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {T T' : E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {Z A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
theorem solution (hZ : Z.det ≠ 0) (hA : IsStrict A) (h : cT σ A * Z + Z * A' = 0)
    {x : Fin n → E} (hx : x ∈ perpX σ J P) {c c' : Fin (r + 1) → E}
    (e : TF r T *ᵥ c + Z *ᵥ c' = (cT σ P * J) *ᵥ x) :
    P *ᵥ (A *ᵥ c) + P' *ᵥ (A' *ᵥ c') ∈ spanX P := by
  have h1 : cT σ A *ᵥ ((cT σ P * J) *ᵥ x) = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have k (a : Fin r) : ((cT σ P * J) *ᵥ x) a.castSucc = 0 := congrFun ((mem_perpX P x).1 hx) a
    simp only [k, mul_zero, Finset.sum_const_zero, zero_add]
    simp [cT, hA _ _ (Fin.le_last _)]
  have h2 : A' *ᵥ c' = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hZ ?_
    rw [← e, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (TF_mul_strict hA).2,
      Matrix.zero_mulVec, zero_add, eq_neg_of_add_eq_zero_left h, Matrix.neg_mulVec, neg_eq_zero] at h1
    rwa [Matrix.mulVec_mulVec]
  rw [h2, Matrix.mulVec_zero, add_zero]
  refine ⟨fun a => (A *ᵥ c) a.castSucc, (Iota.eOf_mulVec P _).trans (congrArg _ ?_)⟩
  ext i
  induction i using Fin.lastCases
  · simp [Matrix.mulVec, dotProduct, hA _ _ (Fin.le_last _)]
  · simp
