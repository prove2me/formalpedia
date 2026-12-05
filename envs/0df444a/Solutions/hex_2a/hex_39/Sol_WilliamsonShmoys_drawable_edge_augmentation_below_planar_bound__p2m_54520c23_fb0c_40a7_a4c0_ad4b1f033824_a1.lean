-- Prove2me | solution 1 for WilliamsonShmoys.drawable_edge_augmentation_below_planar_bound__p2m_54520c23_fb0c_40a7_a4c0_ad4b1f033824_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T02:13:39.024278+00:00
-- url     : https://prove2.me/submissions/d811a459-9610-4cf6-b71e-badb01ddc14d

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_bf.hex_5d.Thm_WilliamsonShmoys_drawable_edge_augmentation_below_planar_bound__p2m_54520c23_fb0c_40a7_a4c0_ad4b1f033824_a1__p2m_54520c23_fb0c_40a7_a4c0_ad4b1f033824_a2

set_option autoImplicit false
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hsmall : (letI : DecidableRel G.Adj := Classical.decRel G.Adj
      G.edgeFinset.card) < 3 * Fintype.card V - 6) :
    ∃ K : SimpleGraph V, G ≤ K ∧ K ≠ G ∧ WilliamsonShmoys.HasPlanarDrawingOn K := by
  first
  | exact (WilliamsonShmoys.drawable_edge_augmentation_below_planar_bound__p2m_54520c23_fb0c_40a7_a4c0_ad4b1f033824_a1__p2m_54520c23_fb0c_40a7_a4c0_ad4b1f033824_a2 G hcard hdraw (by first | assumption | omega | positivity | norm_num | simp_all | linarith))
  | (intros; exact (WilliamsonShmoys.drawable_edge_augmentation_below_planar_bound__p2m_54520c23_fb0c_40a7_a4c0_ad4b1f033824_a1__p2m_54520c23_fb0c_40a7_a4c0_ad4b1f033824_a2 G hcard hdraw (by first | assumption | omega | positivity | norm_num | simp_all | linarith)))
  | (apply WilliamsonShmoys.drawable_edge_augmentation_below_planar_bound__p2m_54520c23_fb0c_40a7_a4c0_ad4b1f033824_a1__p2m_54520c23_fb0c_40a7_a4c0_ad4b1f033824_a2 <;> first | assumption | infer_instance)
