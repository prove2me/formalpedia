-- Prove2me | solution 3 for RayBundle.GraphRealization.vertex_dist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:57:15.120196+00:00
-- url     : https://prove2.me/submissions/5b07b475-b67e-49d8-962a-a77c54378c1f

import Definitions.hex_e0.hex_64.Def_RayBundle_UnitEdgeGraphGeometry

universe u
theorem solution {V : Type u} (T : SimpleGraph V)
    (hT : T.Connected) (e : ℕ ≃ T.edgeSet) (v w : V) :
    dist (RayBundle.GraphRealization.vertex T hT e v) (RayBundle.GraphRealization.vertex T hT e w) = (T.dist v w : ℝ) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
