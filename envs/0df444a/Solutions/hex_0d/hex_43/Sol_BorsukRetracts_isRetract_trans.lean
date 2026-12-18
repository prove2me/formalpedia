-- Prove2me | solution 1 for BorsukRetracts.isRetract_trans
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:10:56.837206+00:00
-- url     : https://prove2.me/submissions/17e95056-f2f9-45fa-b318-7ac28eb73f1b

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

open BorsukRetracts

theorem solution {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hBA : B ⊆ A)
    (hB : IsRetract {a : A | a.1 ∈ B}) (hA : IsRetract A) : IsRetract B := by
  obtain ⟨s, hs⟩ := hB
  obtain ⟨r, hr⟩ := hA
  let g : C({a : A | a.1 ∈ B}, B) :=
    ⟨fun b => ⟨b.1.1, b.2⟩, by fun_prop⟩
  refine ⟨g.comp (s.comp r), ?_⟩
  intro b
  have h1 : r b.1 = ⟨b.1, hBA b.2⟩ := hr ⟨b.1, hBA b.2⟩
  let bb : {a : A | a.1 ∈ B} := ⟨⟨b.1, hBA b.2⟩, b.2⟩
  have h2 : s bb = bb := hs _
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, g, ContinuousMap.coe_mk]
  rw [h1]
  exact congrArg (fun z => z.1.1) h2
