-- Prove2me | solution 1 for BrownOzawa517.pullback
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:53:50.65318+00:00
-- url     : https://prove2.me/submissions/520823d7-7c15-450f-9350-06c438e10026

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.hex_86.hex_19.Def_BrownOzawa_BrownOzawa517

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
theorem solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (f : X → Y) (hf : Continuous f)
    (he : ∀ s : G, ∀ x, f (s • x) = s • f x) (h : AmenableAction G Y) :
    AmenableAction G X := by
  intro F ε hε
  obtain ⟨m, hm, ha⟩ := h F ε hε
  refine ⟨m ∘ f, hm.comp hf, fun s hs x => ?_⟩
  simpa only [Function.comp_apply, he] using ha s hs (f x)
