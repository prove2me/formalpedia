-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.DiscFubiniVolume.ee_cont
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T01:31:50.61854+00:00
-- url     : https://prove2.me/submissions/470a3b5b-10a9-4c0f-be2a-f984b8b5e18e

import Mathlib
import Definitions.hex_ae.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousOnG2SymmetricInterval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory intervalIntegral Set
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DiscFubiniVolume
namespace Formalism.FourierDecayAlt.P.DiscFubiniVolume
theorem _root_.solution (u : ℝ) : Continuous (ee u) := by unfold ee; fun_prop
end Formalism.FourierDecayAlt.P.DiscFubiniVolume
