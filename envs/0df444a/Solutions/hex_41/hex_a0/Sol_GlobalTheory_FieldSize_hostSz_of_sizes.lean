-- Prove2me | solution 1 for GlobalTheory.FieldSize.hostSz_of_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:42:02.205787+00:00
-- url     : https://prove2.me/submissions/25e03510-02e7-47d7-9a0b-57f54f064efe

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HostSzOfSizes
import Theorems.hex_bf.hex_a3.Thm_GlobalTheory_FieldSize_scale_le_rank
import Theorems.hex_2a.hex_14.Thm_Formalism_BasicNotions_logdE_le_two_f_L
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_16.hex_ba.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_one_le_L
import Theorems.hex_50.hex_ed.Thm_GlobalTheory_ConstCompare_six_le_r
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
open scoped IntermediateField
namespace GlobalTheory.FieldSize
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (_Tp : ParamsT D L Pm), SizesAt L →
    (∀ i, Real.log (D.host.g i) ≤ 9 * L.sc.L + 1) → (10 : ℝ) ^ 60 ≤ L.sc.x →
    HostSz D.host L.sc.L ∧ (Sz (FO D) (poR D.R L.sc.L) (poR D.R L.sc.L) → FieldSmall D L) := by
  intro D L P _ S hg hx
  have hL := Pm.one_le_L L
  have h6 := Pm.six_le_r D
  have hf := Pm.two_le_f D
  refine ⟨⟨?_, ?_, ?_, hg, P.pde_log, ?_⟩, fun h => h.2⟩
  · have h : ((62 : ℕ) : ℝ) ≤ D.R.r := le_trans (by norm_num) (hx.trans (scale_le_rank S))
    exact_mod_cast h
  · have h1 := Pm.log_r_le P
    have h2 : Real.log 2 ≤ Real.log (D.R.r : ℝ) := Real.log_le_log (by norm_num) (by linarith)
    linarith [Real.log_two_gt_d9]
  · linarith [Pm.log_f_le P]
  · have h : Real.log |((discr D.host.E : ℤ) : ℝ)| ≤ 2 * D.R.f * L.sc.L := logdE_le_two_f_L P
    rw [div_le_iff₀ (by linarith)]
    nlinarith
end GlobalTheory.FieldSize
