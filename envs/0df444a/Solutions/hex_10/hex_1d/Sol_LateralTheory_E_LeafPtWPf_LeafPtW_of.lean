-- Prove2me | solution 1 for LateralTheory.E.LeafPtWPf.LeafPtW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:50.3313+00:00
-- url     : https://prove2.me/submissions/4bc9b614-80bd-43ae-81a6-4694bc78fa96

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_64.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ProperBaseChangeClosedFiberStrictlyHenselianEqui

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPtWPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.SecondDegreeKilling
namespace LateralTheory.E.LeafPtWPf
theorem _root_.solution (hZ : LeafHrelZero) (hL : LeafClosedLift) (hE : ProperBaseChangeClosedFiberStrictlyHenselianEquivalence) : LateralTheory.E.SecondDegreeKilling.LeafPtW := by
  intro hH q _ k _ hq i B W Y toK ι _ V hV p hp A _ s hA hs m
  obtain ⟨hh, _⟩ := hA
  have hx : ∃ x, s.base x ∈ Set.range ι.base := by
    by_contra hc
    push Not at hc
    apply hs
    rintro _ ⟨x, rfl⟩
    have : s.base x ∈ (V : Set B) := by
      rw [hV]; exact hc x
    exact this
  obtain ⟨w, hw⟩ := hL A ι s hx
  exact hZ (ZMod q) (tw q i) (sch.map (prS p ι s)) (hE hH q k hq i toK ι p hp A s ⟨hh, ‹_›⟩ w hw) m
end LateralTheory.E.LeafPtWPf
