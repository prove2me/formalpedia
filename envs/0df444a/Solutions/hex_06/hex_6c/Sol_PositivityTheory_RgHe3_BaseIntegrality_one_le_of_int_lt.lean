-- Prove2me | solution 1 for PositivityTheory.RgHe3.BaseIntegrality.one_le_of_int_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:50:52.634984+00:00
-- url     : https://prove2.me/submissions/5f2b74f2-1e57-4661-977c-e8b7af1584ac

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f3.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IntegerLowerBounds_BaseOfFarModelsFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.BaseIntegrality
namespace PositivityTheory.RgHe3.BaseIntegrality
theorem _root_.solution {x y : ℝ} {zx zy : ℤ} (hx : x = zx) (hy : y = zy) (h : x < y) : 1 ≤ y - x := by
  rw [hx, hy] at h ⊢
  have h1 : zx < zy := by exact_mod_cast h
  have h2 : (zx : ℝ) + 1 ≤ zy := by exact_mod_cast h1
  linarith
end PositivityTheory.RgHe3.BaseIntegrality
