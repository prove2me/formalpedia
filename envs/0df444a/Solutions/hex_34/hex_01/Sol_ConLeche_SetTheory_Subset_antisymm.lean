-- Prove2me | solution 1 for ConLeche.SetTheory.Subset.antisymm
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T05:54:26.352601+00:00
-- url     : https://prove2.me/submissions/61f477ce-08ef-41d5-9186-349d4790ecbe

import Mathlib
import Definitions.hex_ba.hex_24.Def_conleche_set_theory_core

open ConLeche.SetTheory

universe u

theorem solution {V : Type u} [ConLeche.SetTheory V] {x y : V}
    (h₁ : x ⊆ˢ y) (h₂ : y ⊆ˢ x) : x = y :=
  ConLeche.SetTheory.ext fun z => ⟨h₁ z, h₂ z⟩
