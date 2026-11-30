-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.cd_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:48:52.528391+00:00
-- url     : https://prove2.me/submissions/41a6250a-3dd5-40d8-82c4-89967053b2b4

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
variable {k r : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution {f : X → Mt k r} (hf : ContDiff ℝ n f) (i j : Fin (2 * r + k + 1)) :
    ContDiff ℝ n fun x => f x i j := contDiff_pi.mp (contDiff_pi.mp hf i) j
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
