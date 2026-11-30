-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.sum_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:09:11.679177+00:00
-- url     : https://prove2.me/submissions/38a67753-7c9a-4a38-a262-e20274ce9e87

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
namespace PositivityTheory.RgHe.Dec
theorem _root_.solution (b : Fin (n + 1) ⊕ Fin n → ℕ) (x : Fin (n + 1) ⊕ Fin n) (hx : 0 < b x) :
    ∑ y, Function.update b x (b x - 1) y + 1 = ∑ y, b y := by
  rw [Finset.sum_update_of_mem (mem_univ x), ← Finset.add_sum_erase _ _ (mem_univ x)]
  rw [show (univ \ {x} : Finset _) = univ.erase x from (Finset.erase_eq _ _).symm]
  omega
end PositivityTheory.RgHe.Dec
