-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.IL.pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:18.511735+00:00
-- url     : https://prove2.me/submissions/052020bd-943e-45e0-afc2-b3cc39c5d3df

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
namespace IL
theorem _root_.solution {W Z S : Scheme.{0}} {c : Z ⟶ S} (h : IL c) (v : W ⟶ Z) (hv : IsIntegralHom v) : IL (v ≫ c) := by
  obtain ⟨L, u, l, hu, hl, rfl⟩ := h
  exact ⟨L, v ≫ u, l, inferInstance, hl, Category.assoc _ _ _⟩
end IL
end LateralTheory.E.t_E2Cut
