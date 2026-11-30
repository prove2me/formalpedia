-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.continuous_expL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:21:27.679248+00:00
-- url     : https://prove2.me/submissions/00e3b56f-2658-43fc-a28a-5deb8388beed

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_2f.hex_eb.Thm_P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_continuous_expM__4cb7237a7334

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (S : Set (Mx k r)) : Continuous (expL S) := by
  have h1 : Continuous (fun x : EuclideanSpace ℝ (IxE k r) => unrealify x) :=
    (unrealL' k r).continuous_of_finiteDimensional
  have h3 : Continuous (fun x : lieE S => (unrealify (x : EuclideanSpace ℝ (IxE k r)) : Mx k r)) :=
    h1.comp continuous_subtype_val
  exact continuous_expM'.comp h3
end Formalism.MainNotions.FrameBoundFromBesselTorus
