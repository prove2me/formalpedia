-- Prove2me | solution 1 for LateralTheory.E.RelNormPf.closedAt_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:05:16.541617+00:00
-- url     : https://prove2.me/submissions/61f10c23-1b46-46e0-a469-b69a58cc2b04

import Definitions.hex_d0.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfAff
import Definitions.hex_19.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf
namespace LateralTheory.E.RelNormPf
theorem _root_.solution {X N T : Scheme.{0}} (c' : X ⟶ N) (k' : N ⟶ T) (V : T.Opens)
    (h : ClosedAt c' (k' ⁻¹ᵁ V)) (hs : Function.Surjective (k'.app V)) : ClosedAt (c' ≫ k') V := by
  intro b hb
  obtain ⟨p, hm, hp⟩ := hb
  obtain ⟨a', ha'⟩ := h b ⟨p.map (k'.app V).hom, hm.map _, (Polynomial.eval₂_map (p := p) (k'.app V).hom (c'.app (k' ⁻¹ᵁ V)).hom b).trans hp⟩
  obtain ⟨a, rfl⟩ := hs a'
  exact ⟨a, ha'⟩
end LateralTheory.E.RelNormPf
