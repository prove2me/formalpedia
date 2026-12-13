-- Prove2me | solution 1 for MindUploadOpen.ConvexCodes.polytope_implies_open_convex
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:16:31.767682+00:00
-- url     : https://prove2.me/submissions/64efda52-d95e-43f9-be9f-f564b95ec9d7

import Definitions.hex_4f.hex_34.Def_MOP_ConvexCodes

open scoped BigOperators
theorem solution
    (n d : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (h : MindUploadOpen.ConvexCodes.PolytopeIn n d C) :
    MindUploadOpen.ConvexCodes.OpenConvexIn n d C := by
  obtain ⟨V, hV⟩ := h
  refine ⟨MindUploadOpen.ConvexCodes.polygonalFamily V, fun i => ⟨isOpen_interior, ?_⟩, hV⟩
  exact (convex_convexHull ℝ _).interior
