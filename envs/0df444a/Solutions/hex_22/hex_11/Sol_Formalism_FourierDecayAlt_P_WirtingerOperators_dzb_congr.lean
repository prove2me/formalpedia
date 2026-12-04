-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WirtingerOperators.dzb_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:21:55.152839+00:00
-- url     : https://prove2.me/submissions/d67bc01e-e236-4588-aa14-7d21b0d45fd1

import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Definitions.hex_fa.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {j : ℕ}
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
theorem _root_.solution {F G : ℂ → E} {τ : ℂ} (h : F =ᶠ[𝓝 τ] G) : PBP.dzb F τ = PBP.dzb G τ := by
  unfold PBP.dzb; rw [h.fderiv_eq]
end Formalism.FourierDecayAlt.P.WirtingerOperators
