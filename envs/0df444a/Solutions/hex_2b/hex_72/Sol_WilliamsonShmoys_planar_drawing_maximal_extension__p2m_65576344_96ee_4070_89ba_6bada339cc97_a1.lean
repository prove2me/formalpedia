-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_maximal_extension__p2m_65576344_96ee_4070_89ba_6bada339cc97_a1
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:54:58.608839+00:00
-- url     : https://prove2.me/submissions/86e73334-4cfd-4050-8e71-78a08d6ff685

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

set_option autoImplicit false
theorem _root_.solution {V : Type} [Fintype V] [LinearOrder V] (Y : SimpleGraph V) (hY : WilliamsonShmoys.HasPlanarDrawingOn Y) : ∃ H : SimpleGraph V, (∀ u v, Y.Adj u v → H.Adj u v) ∧ Y.edgeSet.ncard ≤ H.edgeSet.ncard ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧ (∀ K : SimpleGraph V, (∀ u v, H.Adj u v → K.Adj u v) → WilliamsonShmoys.HasPlanarDrawingOn K → K.edgeSet.ncard ≤ H.edgeSet.ncard) := by
  classical
  let graphs : Set (SimpleGraph V) := {K | Y ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K}
  obtain ⟨H, hH, hmax⟩ := graphs.exists_max_image
    (fun K => K.edgeSet.ncard) (Set.toFinite _) ⟨Y, le_rfl, hY⟩
  change Y ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H at hH
  refine ⟨H, hH.1, hmax Y ⟨le_rfl, hY⟩, hH.2, ?_⟩
  intro K hHK hK
  exact hmax K ⟨hH.1.trans hHK, hK⟩

