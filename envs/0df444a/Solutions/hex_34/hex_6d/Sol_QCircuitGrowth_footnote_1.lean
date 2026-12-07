-- Prove2me | solution 1 for QCircuitGrowth.footnote_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:03:15.085485+00:00
-- url     : https://prove2.me/submissions/c81854c4-29bf-4214-8021-c133e836b587

import Mathlib

open Pointwise

theorem solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X Y : Set G) : X * closure Y ⊆ closure (X * Y) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hc : Continuous (fun z : G => x * z) := continuous_const.mul continuous_id
  have h1 : (fun z : G => x * z) '' closure Y ⊆ closure ((fun z : G => x * z) '' Y) :=
    image_closure_subset_closure_image hc
  refine closure_mono ?_ (h1 ⟨y, hy, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact Set.mul_mem_mul hx hz
