-- Prove2me | solution 1 for BorsukRetracts.hasFixedPointProperty_of_rDominates
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:11:07.754766+00:00
-- url     : https://prove2.me/submissions/dd6b1415-c29f-4387-b15b-bcd4e0d9e1bb

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

open BorsukRetracts

theorem solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : RDominates X Y) (hX : HasFixedPointProperty X) : HasFixedPointProperty Y := by
  obtain ⟨f, g, hfg⟩ := h
  intro φ
  obtain ⟨x, hx⟩ := hX (g.comp (φ.comp f))
  refine ⟨f x, ?_⟩
  have : f (g (φ (f x))) = f x := by
    simp only [ContinuousMap.comp_apply] at hx
    rw [hx]
  rw [hfg] at this
  exact this
