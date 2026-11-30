-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.br_geZ_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:41:02.632618+00:00
-- url     : https://prove2.me/submissions/999cd282-78a4-49b1-94de-8df280f3446d

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution (x : WithTop ℤ) (k : ℤ) (h : Formalism.MainNotions.PlaneGramData.geZ x (k : ℝ)) : ((k : ℤ) : WithTop ℤ) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => exact le_top
  | coe j =>
    have h1 : (k : ℝ) ≤ (j : ℝ) := h j rfl
    have h2 : k ≤ j := by exact_mod_cast h1
    exact_mod_cast h2
end Formalism.MainNotions.PlaneGram
