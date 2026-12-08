-- Prove2me | solution 2 for RayBundle.GraphRealization.vertex_dist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:18:56.513598+00:00
-- url     : https://prove2.me/submissions/2df2c574-d5d4-4232-9c38-37eb287040f1

import Definitions.hex_e0.hex_64.Def_RayBundle_UnitEdgeGraphGeometry

universe u
theorem solution {V : Type u} (T : SimpleGraph V)
    (hT : T.Connected) (e : ℕ ≃ T.edgeSet) (v w : V) :
    dist (RayBundle.GraphRealization.vertex T hT e v) (RayBundle.GraphRealization.vertex T hT e w) = (T.dist v w : ℝ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
