-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RInvCB.hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:02:25.556156+00:00
-- url     : https://prove2.me/submissions/a54856c5-30cf-4f3a-bb45-3a0a09570cbd

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_9a.hex_f8.Thm_P2M_Formalism_FourierDecayAlt_P_Qx2_hpk_sq__e1ad91698796
import Theorems.hex_aa.hex_dd.Thm_P2M_Formalism_FourierDecayAlt_P_Ux10_hpk_sq__fc470001abcf
import Theorems.hex_e0.hex_3b.Thm_P2M_Formalism_FourierDecayAlt_P_Ux1_hpk_sq__7d0cb96087ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RInvCB
theorem _root_.solution : Hpk k r * Hpk k r = 1 := Formalism.FourierDecayAlt.P.Qx2.hpk_sq'
end Formalism.FourierDecayAlt.P.CutMP.RInvCB
