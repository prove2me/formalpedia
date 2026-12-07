-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBJ.Fub.xiE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:44:02.246569+00:00
-- url     : https://prove2.me/submissions/05a36a25-2c52-4fa5-8886-55f9c6eb8b6e

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_bf.hex_ad.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_xiE_apply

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
theorem solution (η : U.XiH (p + s) 0 (sigQ σh σb)) :
    xiE σh σb η = (((Matrix.of.symm (aN σh σb η.2.1), Matrix.of.symm (bN p s η.2.2)),
      (v1 σh σb η.2.1, u1 p s η.2.2)), ((Dx2.SL.uniqueT s).toInhabited.default, (v2 σh σb η.2.1, u2 p s η.2.2))) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
