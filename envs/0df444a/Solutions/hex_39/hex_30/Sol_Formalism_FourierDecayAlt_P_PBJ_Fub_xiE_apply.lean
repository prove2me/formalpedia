-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.xiE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:12:34.566016+00:00
-- url     : https://prove2.me/submissions/7c7520c5-3ca5-483d-8ef8-d6f624847b05

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (η : U.XiH (p + s) 0 (sigQ σh σb)) :
    xiE σh σb η = (((Matrix.of.symm (aN σh σb η.2.1), Matrix.of.symm (bN p s η.2.2)),
      (v1 σh σb η.2.1, u1 p s η.2.2)), ((Dx2.SL.uniqueT s).toInhabited.default, (v2 σh σb η.2.1, u2 p s η.2.2))) := by
  rfl
end Formalism.FourierDecayAlt.P.PBJ.Fub
