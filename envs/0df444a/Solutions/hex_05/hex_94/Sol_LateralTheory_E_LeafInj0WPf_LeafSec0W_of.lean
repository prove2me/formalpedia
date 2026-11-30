-- Prove2me | solution 1 for LateralTheory.E.LeafInj0WPf.LeafSec0W_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:02:29.006568+00:00
-- url     : https://prove2.me/submissions/2ac19509-069c-49eb-a0b3-6b02fb136c84

import Definitions.hex_7c.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafInj0Of
import Definitions.hex_9a.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_EtaleStandingHypothesesImplyRestrictionAxiom
import Theorems.hex_a3.hex_36.Thm_LateralTheory_E_LeafInj0WPf_etale_standing_hypotheses_imply_restriction_axiom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafInj0WPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf
namespace LateralTheory.E.LeafInj0WPf
theorem _root_.solution (hT : LeafSecTw) : LeafSec0W := by
  intro hH q _ k _ hq i B W s ι _ U h h0 x hx
  obtain ⟨e, hnat, -⟩ := ((etale_standing_hypotheses_imply_restriction_axiom hH) (ZMod q) (tw q i)).2
  obtain ⟨t, rfl⟩ := (e U.left).surjective h
  rw [hnat] at h0
  have h1 : Sec.res (prB ι U) t = 0 := (e _).injective (by rw [h0, map_zero])
  obtain ⟨U', a, y, hy, h2⟩ := hT q k hq i s ι U t h1 x hx
  exact ⟨U', a, y, hy, by rw [hnat, h2, map_zero]⟩
end LateralTheory.E.LeafInj0WPf
