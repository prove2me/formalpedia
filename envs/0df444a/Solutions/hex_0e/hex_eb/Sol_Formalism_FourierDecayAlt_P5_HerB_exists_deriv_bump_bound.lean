-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.exists_deriv_bump_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:56:48.811046+00:00
-- url     : https://prove2.me/submissions/8d11f28d-56af-4dc6-87c7-aa8ca476d151

import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution : ∃ C : ℝ, ∀ t, ‖deriv bumpR t‖ ≤ C := by
  have hc : Continuous (deriv bumpR) := (bumpR.contDiff (n := 1)).continuous_deriv le_rfl
  exact hc.bounded_above_of_compact_support bumpR.hasCompactSupport.deriv
end Formalism.FourierDecayAlt.P5.HerB
