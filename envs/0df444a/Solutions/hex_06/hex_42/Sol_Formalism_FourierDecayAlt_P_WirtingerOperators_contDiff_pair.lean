-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WirtingerOperators.contDiff_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:31:21.342003+00:00
-- url     : https://prove2.me/submissions/a33c55c0-96fe-4b4a-b3a9-9a8e5038e52e

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {j : ℕ}
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
theorem _root_.solution (τ : ℂ) : ContDiff ℝ ∞ fun Z : MJ j => ((τ, (Z : Fin j → Fin j → ℂ)) : ℂ × (Fin j → Fin j → ℂ)) :=
  contDiff_const.prodMk contDiff_id
end Formalism.FourierDecayAlt.P.WirtingerOperators
