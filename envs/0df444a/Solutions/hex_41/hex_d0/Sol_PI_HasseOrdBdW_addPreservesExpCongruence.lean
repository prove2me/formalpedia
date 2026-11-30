-- Prove2me | solution 1 for PI.HasseOrdBdW.addPreservesExpCongruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:35:27.788264+00:00
-- url     : https://prove2.me/submissions/61b99cbd-d508-4ae8-aba7-3f6d6c7e977f

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_c7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_AddPreservesExpCongruence
import Theorems.hex_49.hex_ef.Thm_PI_HasseOrdBdW_isUnif_unifO
import Theorems.hex_e6.hex_a0.Thm_PI_HasseOrdBdW_isDVRAt_pt
import Theorems.hex_e9.hex_0e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ordV_smul
import Theorems.hex_31.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ordV_zero
import Theorems.hex_f9.hex_6b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.HasseOrdBdW
theorem _root_.solution : S3 := by
  intro D B P j X ka wL wF G la Q hP hC ζ
  obtain ⟨hfd, hred, hgen⟩ := hC
  have hU := isUnif_unifO G la hfd
  have := isDVRAt_pt G la hP hfd hred ζ
  refine ⟨ordV_zero Q.c ζ hU hgen, fun m v => ?_⟩
  show ordV (unifO X la G.N) ζ Q.e Q.c v ≤ ordV (unifO X la G.N) ζ Q.e Q.c (m • v)
  rw [← Int.cast_smul_eq_zsmul (OsK X la G.w) m v, ordV_smul Q.c ζ hU hgen]
  exact le_add_of_nonneg_left (ord_nonneg ζ hU (intCast_mem _ m))
end PI.HasseOrdBdW
