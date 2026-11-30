-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.lmulM_cjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:02:09.786033+00:00
-- url     : https://prove2.me/submissions/da18a957-9c9e-484b-b111-e2645721302a

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_38.hex_2c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_mul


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
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (s : Mx k r) (x : Mt k r) :
    lmulM s (cjT k r κ τ x) = cjT k r κ τ (lmulM (cjI k r κ τ s) x) := by
  funext i j
  show (s * cj k r κ τ (Matrix.of x)) i j = cj k r κ τ (cjI k r κ τ s * Matrix.of x) i j
  rw [cj_mul hκ hτ, cj_cjI hκ hτ]
end Formalism.MainNotions.FrameBoundFromBesselTorus
