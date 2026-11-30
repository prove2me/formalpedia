-- Prove2me | solution 1 for LateralTheory.E.LeafCloseBCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:05:28.677509+00:00
-- url     : https://prove2.me/submissions/27c6b73e-1411-45dc-a6bb-40f7b0015fa3

import Definitions.hex_15.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadVCut
import Definitions.hex_21.hex_8e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCloseBCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafCloseBCut
namespace LateralTheory.E.LeafCloseBCut
theorem _root_.solution (h1 : LeafProjModel) (h2 : LeafDimOpen) : LateralTheory.E.LeafSpreadVCut.LeafCloseB := by
  intro k _ A _ _ _ _
  obtain ⟨B, b, ι, hB, hb, hι, hc⟩ := h1 k A
  refine ⟨B, b, ι, hB, hb, hι, hc, ?_⟩
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum A) := inferInstance
  have hemb := ι.isOpenEmbedding
  calc topologicalKrullDim B ≤ topologicalKrullDim (Set.range ι) :=
        h2 k b hB _ hemb.isOpen_range ⟨ι x, x, rfl⟩
    _ = topologicalKrullDim (Sp A) :=
        (IsHomeomorph.topologicalKrullDim_eq _ (hemb.isEmbedding.toHomeomorph).isHomeomorph).symm
    _ = ringKrullDim A := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A
end LateralTheory.E.LeafCloseBCut
