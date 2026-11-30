-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.half_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T14:34:54.621078+00:00
-- url     : https://prove2.me/submissions/fc7231ff-d26d-46ae-a63e-62947464c6c9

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
theorem _root_.solution {x : ℝ} (h : ∃ z : ℤ, x = z + 1 / 2) : x ≠ 0 := by
  obtain ⟨z, rfl⟩ := h
  intro h0
  have h1 : ((2 * z + 1 : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  have h2 : (2 * z + 1 : ℤ) = 0 := by exact_mod_cast h1
  omega
end PositivityTheory.RgHe.Dec
