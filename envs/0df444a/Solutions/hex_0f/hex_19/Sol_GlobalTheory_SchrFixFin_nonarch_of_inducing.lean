-- Prove2me | solution 1 for GlobalTheory.SchrFixFin.nonarch_of_inducing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:25:23.194086+00:00
-- url     : https://prove2.me/submissions/05e9b38b-8080-46b2-944d-e28d9bc1a84c

import Mathlib
set_option autoImplicit false

theorem solution {G S : Type} [AddGroup G] [TopologicalSpace G] [NonarchimedeanAddGroup G]
    [AddGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S] (f : S →+ G) (hf : Topology.IsInducing f) :
    NonarchimedeanAddGroup S := by
  refine ⟨fun U hU => ?_⟩
  rw [hf.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
  obtain ⟨U', hU', hsub⟩ := hU
  obtain ⟨W, hW⟩ := NonarchimedeanAddGroup.is_nonarchimedean U' hU'
  refine ⟨W.comap f hf.continuous, ?_⟩
  intro x hx
  exact hsub (hW hx)
