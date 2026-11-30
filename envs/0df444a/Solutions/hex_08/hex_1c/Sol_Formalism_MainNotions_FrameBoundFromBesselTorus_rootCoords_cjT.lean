-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.rootCoords_cjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:11.808841+00:00
-- url     : https://prove2.me/submissions/f77c38bb-2626-4f9c-a067-6da695433d1c

import Definitions.hex_be.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TrD
import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Theorems.hex_77.hex_06.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_flagMat_cj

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
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (γ : Point ℂ (r + 1)) (x : Mt k r) (p : rootPat γ) :
    rootCoords k r ((τ : ℂ) • z) γ (cjT k r κ τ x) p =
      ((tF r κ τ p.1.2.val / tF r κ τ p.1.1.val : ℝ) : ℂ) * rootCoords k r z γ x p := by
  have hp := (Finset.mem_filter.mp p.2).2.1
  have hi : p.1.1.val < r := by
    have h1 : p.1.1.val < p.1.2.val := hp
    have h2 := p.1.2.isLt
    omega
  unfold rootCoords
  rw [of_cjT]
  exact flagMat_cj hκ hτ hz (Matrix.of x) p.1.1 p.1.2 hi
end Formalism.MainNotions.FrameBoundFromBesselTorus
