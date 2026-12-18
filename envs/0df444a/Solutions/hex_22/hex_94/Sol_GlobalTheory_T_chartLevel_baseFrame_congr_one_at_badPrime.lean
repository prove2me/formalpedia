-- Prove2me | solution 1 for GlobalTheory.T.chartLevel_baseFrame_congr_one_at_badPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:24:53.728743+00:00
-- url     : https://prove2.me/submissions/daa25eda-9364-4e26-b67b-d7044dc46768

import Mathlib
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartLevelBaseFrameCongrOneAtBadPrime
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartLevelBaseFrameCongrOneAtBadPrimeStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_19.hex_60.Thm_GlobalTheory_TwV_congAt_fb_lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ (i : ℕ) (hi : i ≤ D.R.m) (β : (St i hi).Ch) (x : UA D i hi) p (κ : ((St i hi).K β).lev.U), IsPtAd A a i hi β x p → ∀ P : SB t μ, CongAt (seamP t.seam P.1) 0 ((ratA D.host.F (A.fb i hi β P))⁻¹ * κ.1 * ratA D.host.F (A.fb i hi β P)) ∧ CongAt (seamP t.seam P.1) 0 ((ratA D.host.F (A.fb i hi β P))⁻¹ * κ.1 * ratA D.host.F (A.fb i hi β P))⁻¹) := by
  first | exact @GlobalTheory.TwV.congAt_fb_lev | exact GlobalTheory.TwV.congAt_fb_lev | (intros; apply GlobalTheory.TwV.congAt_fb_lev <;> assumption)
end _root_.GlobalTheory.T
