-- Prove2me | solution 1 for GlobalTheory.GradedNorm.Comparable.abs_log_lminor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:35:42.899725+00:00
-- url     : https://prove2.me/submissions/3b66f2b7-a624-49c9-8475-3ec16ca64ddc

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
import Theorems.hex_8a.hex_51.Thm_GlobalTheory_GradedNorm_Comparable_lminor_eq_det
import Theorems.hex_0c.hex_ff.Thm_GlobalTheory_GradedNorm_Comparable_lminor_re
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_62.hex_b4.Thm_GlobalTheory_CompMetric_det_re_le_of_sub
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.GradedNorm GlobalTheory.GradedNorm.Comparable
open Matrix ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.GradedNorm.Comparable
theorem _root_.solution {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {m : ℝ} (hm : 1 ≤ m) (hA : A.PosDef) (hB : B.PosDef)
    (h1 : (((m : ℂ) • B) - A).PosSemidef) (h2 : (((m : ℂ) • A) - B).PosSemidef) (k : Fin (n + 1)) :
    |Real.log (lminor A k).re - Real.log (lminor B k).re| ≤ k * Real.log m := by
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm
  obtain ⟨a1, -⟩ := lminor_re hA k
  obtain ⟨b1, -⟩ := lminor_re hB k
  have u := GlobalTheory.CompMetric.det_re_le_of_sub hm0.le hA h1
    ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix id (Fin.castLE (Nat.le_of_lt_succ k.isLt)))
  have v := GlobalTheory.CompMetric.det_re_le_of_sub hm0.le hB h2
    ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix id (Fin.castLE (Nat.le_of_lt_succ k.isLt)))
  rw [← lminor_eq_det, ← lminor_eq_det] at u v
  have hpow : 0 < m ^ (k : ℕ) := pow_pos hm0 _
  have lu := Real.log_le_log a1 u
  have lv := Real.log_le_log b1 v
  rw [Real.log_mul hpow.ne' b1.ne', Real.log_pow] at lu
  rw [Real.log_mul hpow.ne' a1.ne', Real.log_pow] at lv
  rw [abs_le]
  constructor <;> linarith
end GlobalTheory.GradedNorm.Comparable
