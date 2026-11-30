-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.LeafCoordsPointRes_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:24.57883+00:00
-- url     : https://prove2.me/submissions/4010c6b5-4703-4125-ba32-5acaaa447469

import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution (hT : LeafResT) (hY : LeafResY) : LeafCoordsPointRes := by
  intro d e A B _ _ _ I hB hBI P _ hIP
  obtain ⟨t, ht⟩ := hT d e A B I hB hBI P hIP
  obtain ⟨y, hy⟩ := hY d e A B I hB hBI P hIP t ht
  exact ⟨t, y, ht, hy⟩
end LateralTheory.E.LeafCoordsPointResPf
