-- Prove2me | solution 1 for LateralTheory.E.LeafInj0WPf.LeafInj0W_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:46.974813+00:00
-- url     : https://prove2.me/submissions/41acd595-9fc8-42eb-9b19-bb66bb1e19b8

import Definitions.hex_7c.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafInj0Of
import Definitions.hex_9a.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_EtaleStandingHypothesesImplyRestrictionAxiom
import Theorems.hex_3a.hex_36.Thm_LateralTheory_E_LeafInj0WPf_fgtInj0
import Theorems.hex_57.hex_dd.Thm_LateralTheory_E_LeafInj0WPf_fgtPull
import Theorems.hex_c3.hex_41.Thm_LateralTheory_E_LeafInj0WPf_fgtNat
import Theorems.hex_a3.hex_36.Thm_LateralTheory_E_LeafInj0WPf_etale_standing_hypotheses_imply_restriction_axiom
import Theorems.hex_05.hex_94.Thm_LateralTheory_E_LeafInj0WPf_LeafSec0W_of
import Theorems.hex_a0.hex_51.Thm_LateralTheory_E_LeafDegCut_Cov_all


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
theorem _root_.solution (hT : LeafSecTw) : LeafInj0W := by
  intro hH q _ k _ hq i B W Y0 Y1 Y2 s ι _ V hV p g1 g2 hp1 hp2 hp3 hS U c x hx
  obtain ⟨U', a, y, hy, hz⟩ := LeafSec0W_of hT hH q k hq i s ι U _ (fgtPull (ZMod q) (tw q i) (sch.map (prB ι U)) 0 c) x hx
  refine ⟨U', a, y, hy, Cov.all ?_⟩
  intro U'' b
  apply fgtInj0 (ZMod q) (tw q i) (sch.map (prB ι U''))
  · exact ((etale_standing_hypotheses_imply_restriction_axiom hH) (ZMod q) (tw q i)).1 _ (-1) (by norm_num)
  · rw [fgtNat]
    have e : (b ≫ a).left = b.left ≫ a.left := rfl
    rw [e, Functor.map_comp, pull_comp, hz, map_zero]
end LateralTheory.E.LeafInj0WPf
