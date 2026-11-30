-- Prove2me | solution 1 for LateralTheory.E.LeafPairFPPf.fp_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:01:01.473051+00:00
-- url     : https://prove2.me/submissions/90a5ff6a-4446-45bf-a2df-c49fc5995de7

import Definitions.hex_12.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendFPPf
import Definitions.hex_e9.hex_d7.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairFPPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafDescendFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafPairFPPf
namespace LateralTheory.E.LeafPairFPPf
theorem _root_.solution {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) (hf : FP f) : FP (pullback.snd f g) := by
  obtain ⟨h1, h2, h3⟩ := hf
  exact ⟨inferInstance, inferInstance, inferInstance⟩
end LateralTheory.E.LeafPairFPPf
