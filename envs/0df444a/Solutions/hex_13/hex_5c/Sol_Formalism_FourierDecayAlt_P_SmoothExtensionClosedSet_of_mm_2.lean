-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.of_mm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:29.514408+00:00
-- url     : https://prove2.me/submissions/6293be37-fcc3-422b-877e-7ecde468f200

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
theorem solution (A B : Mt k r) : Matrix.of (mm A B) = Matrix.of A * Matrix.of B := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
