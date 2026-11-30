-- Prove2me | solution 1 for Formalism.L2.Th1.D.first_level_curve_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:28:57.683748+00:00
-- url     : https://prove2.me/submissions/086701c5-fe98-4b6c-b326-3c8439e573ae

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_7d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementE
import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_cc.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_LubinTateLogIsArtinHasse
import Theorems.hex_60.hex_53.Thm_Formalism_L2_Th1_D_theta_homomorphism
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_fa.hex_fc.Thm_Formalism_L2_Th1_D_EAux_intModel
import Theorems.hex_1b.hex_14.Thm_Formalism_L2_Th1_D_phi_comparison
import Theorems.hex_3a.hex_29.Thm_Formalism_L2_Th1_A_bridgeCurve
import Theorems.hex_f7.hex_51.Thm_Formalism_L2_Th1_A_bridgeLaw
import Theorems.hex_06.hex_19.Thm_Formalism_L2_Th1_A_bridgeWp
import Theorems.hex_b1.hex_34.Thm_Formalism_L2_Th1_B_f1O
import Theorems.hex_c8.hex_ce.Thm_Formalism_L2_Th1_D_transport_first_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp BHyp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog BetaHyp)
open Formalism.L2.Th1.A (shortW logSer expSer fgl wpReg iSer xS IntModel)
open Formalism.L2.Th1.B (fLog lU sigS phO)
open EAux
namespace Formalism.L2.Th1.D
theorem _root_.solution : CurveExponentCoboundaryCocycle := by
  intro K _ _ _ l hl h2l hn F hF g2 g3 s2 ε hg2 hg3 hε hθ
  have ht := norm_two hl h2l hn
  have hW := intModel hg2 hg3 ht
  obtain ⟨hLaw, hInv, -⟩ := Formalism.L2.Th1.A.bridgeLaw K (shortW g2 g3) hW
  have hO := Formalism.L2.Th1.B.f1O K _ _ s2 _ _ _ _ _ _ (Formalism.L2.Th1.A.bridgeWp K (shortW g2 g3))
    hLaw hInv (Formalism.L2.Th1.A.bridgeCurve K (shortW g2 g3) hW) ht
  exact transport_first_level K l hl hn F hF (fgl (shortW g2 g3)) (thetaS l g2 g3 ε) (phCurve g2 g3 s2)
    (phFF l g2 g3 s2 ε) hLaw.1 hθ (theta_homomorphism K l hl hn F hF g2 g3 ε).2
    ⟨hO.1, hO.2.2.1, hO.2.2.2⟩ (phi_comparison K l hl g2 g3 s2 ε hε hθ)
end Formalism.L2.Th1.D
