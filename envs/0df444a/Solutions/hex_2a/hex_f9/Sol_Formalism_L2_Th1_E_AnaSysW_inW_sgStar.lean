-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.inW_sgStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:12:15.599161+00:00
-- url     : https://prove2.me/submissions/73d28f51-10e7-4173-9899-7d0eb968c1c5

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_8c.hex_62.Thm_Formalism_L2_Th1_E_AnaSysW_lg0
import Theorems.hex_f9.hex_77.Thm_Formalism_L2_Th1_E_AnaSysW_lg1
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_eb.hex_48.Thm_Formalism_L2_Th1_B_Map_baseChangeCompatible
import Theorems.hex_18.hex_9a.Thm_Formalism_L2_Th1_B_Ph_logSigmaPullbackSpec
import Theorems.hex_11.hex_55.Thm_Formalism_L2_Th1_E_AnaSys_lg0
import Theorems.hex_e2.hex_0b.Thm_Formalism_L2_Th1_E_AnaSys_lg1
import Theorems.hex_51.hex_ad.Thm_Formalism_L2_Th1_E_AnaSys_taylorSgStar
import Theorems.hex_b5.hex_94.Thm_Formalism_L2_Th1_F_taylorSgStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution : inW l ι W (F.sgStar L) = X * B.fExp (-(phW l L ι W)) := by
  have hT : F.taylor0 (F.sgStar L) = B.sgStar (F.s2 L) (F.pSeries L) := AnaSys.taylorSgStar L
  have hM := (B.Map.baseChangeCompatible ℂ ℂ_[l] (ι : ℂ →+* ℂ_[l]) (F.s2 L) 0 0 (F.pSeries L) 0
    PowerSeries.X 0 (by simp) (by simp) (by simp)).2.1
  have hD := (B.Ph.logSigmaPullbackSpec ℂ_[l] (ι (F.s2 L)) (PowerSeries.map (ι : ℂ →+* ℂ_[l]) (F.pSeries L))
    (A.logSer W) (lg0 (W := W)) (lg1 (W := W))).2
  unfold inW phW
  rw [hT, hM]
  exact hD
end Formalism.L2.Th1.E.AnaSysW
