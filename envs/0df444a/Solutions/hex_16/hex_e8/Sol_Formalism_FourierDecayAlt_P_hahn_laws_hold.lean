-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.hahn_laws_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:59:52.119411+00:00
-- url     : https://prove2.me/submissions/b6d77d1e-319b-4ab9-9b5e-f44dc4891bcb

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_d0.hex_80.Thm_Formalism_FourierDecayAlt_P_euler_commute
import Theorems.hex_15.hex_f2.Thm_Formalism_FourierDecayAlt_P_euler_coordinates
import Theorems.hex_7c.hex_72.Thm_Formalism_FourierDecayAlt_P_euler_leibniz
import Theorems.hex_1c.hex_bc.Thm_Formalism_FourierDecayAlt_P_function_nonzero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.HahnLaws := by
  intro r TT
  have hL := Formalism.FourierDecayAlt.P.euler_leibniz
  have hC := Formalism.FourierDecayAlt.P.euler_coordinates
  have hM := Formalism.FourierDecayAlt.P.euler_commute
  have hN := Formalism.FourierDecayAlt.P.function_nonzero
  refine ⟨fun v f g => hL r v f g, fun v w => (hC r v w 0).1, fun v w => hM r v w, fun v => ?_, ?_, ?_⟩
  · exact isUnit_iff_ne_zero.2 (hN r v 0).1
  · exact isUnit_iff_ne_zero.2 (hN r M.vz TT).2
  · exact inferInstanceAs (Nontrivial (M.Fn r))
end Formalism.FourierDecayAlt.P
