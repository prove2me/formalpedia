-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.norm_le_gN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:44.769638+00:00
-- url     : https://prove2.me/submissions/34542abb-426f-4581-8c08-d2d598d71227

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Theorems.hex_1f.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux5_entry_le_gN
import Theorems.hex_92.hex_d8.Thm_Formalism_FourierDecayAlt_P_Ux6_entry_le_gN
import Theorems.hex_08.hex_6c.Thm_PI_PolynomialProperness_GN_entry_le_gN
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg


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
theorem _root_.solution (x : Mt k r) : ‖x‖ ≤ B.gN (Matrix.of x) := by
  refine (pi_norm_le_iff_of_nonneg (GN.gN_nonneg _)).2 fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (GN.gN_nonneg _)).2 fun j => ?_
  exact GN.entry_le_gN (Matrix.of x) i j
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
