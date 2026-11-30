-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.capRep_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:33:28.343813+00:00
-- url     : https://prove2.me/submissions/e733f045-e784-49be-82a1-fd11bc6d3cc1

import Definitions.hex_04.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DframeCommute
import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_2c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetCornerMatrixLevelZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution {Wp : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] {a b m : ℕ} (h : a = b)
    (π : Q.Mx k b → (Wp →L[ℂ] Wp)) (Bs : Fin m → Fin (2 * a + k + 1) → ℂ) (w : ℂ) (v : Wp) :
    Q.capRep k a (fun y => π (D.castM h y)) Bs w v = Q.capRep k b π (fun c => D.castV h (Bs c)) w v := by
  subst h
  rfl
end Formalism.FourierDecayAlt.P.PBI
