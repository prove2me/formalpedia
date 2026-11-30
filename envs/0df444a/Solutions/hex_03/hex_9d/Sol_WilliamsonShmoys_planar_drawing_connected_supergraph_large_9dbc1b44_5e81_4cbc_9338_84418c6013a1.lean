-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_connected_supergraph_large_9dbc1b44_5e81_4cbc_9338_84418c6013a1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T05:33:06.045+00:00
-- url     : https://prove2.me/submissions/6647d9bc-44f8-4d5f-b881-3b89c5926f59
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_d5.hex_a0.Thm_WilliamsonShmoys_planar_drawing_one_edge_extension
import Theorems.hex_13.hex_c6.Thm_WilliamsonShmoys_planar_extension_step_closes

set_option autoImplicit false

 theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V,
      (∀ ⦃u v : V⦄, G.Adj u v → H.Adj u v) ∧
      WilliamsonShmoys.HasPlanarDrawingOn H ∧
      H.Connected := by
  exact WilliamsonShmoys.planar_extension_step_closes G hG (by
    intro K hGK hK hKDisconnected
    exact WilliamsonShmoys.planar_drawing_one_edge_extension K hK hKDisconnected)