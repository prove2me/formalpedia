-- Prove2me | solution 1 for CuiWangWei2026.lb_singleton_need
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:34:25.064949+00:00
-- url     : https://prove2.me/submissions/7ec16e0b-5c75-41ba-b654-2055bcfe72b9

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (n m : ℕ) (high : Fin n → Fin m → Bool)
    (X : Fin n → Finset (Fin m)) (hE : IsEFX (lbVal n m high) X)
    (i j : Fin n) (h g : Fin m) (hi : X i = {h}) (hg : g ∈ X j) (hj : 2 ≤ (X j).card) :
    lbVal n m high i {g} ≤ lbVal n m high i {h} := by
  have key : ∀ T : Finset (Fin m), g ∈ T → lbVal n m high i {g} ≤ lbVal n m high i T := by
    intro T hT
    by_cases hc : T.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      rw [Finset.mem_singleton.mp hT]
    · have hne : T ≠ ∅ := Finset.ne_empty_of_mem hT
      simp only [lbVal, hne, hc, if_false, Finset.singleton_ne_empty, Finset.card_singleton, if_true]
      split_ifs <;> linarith
  obtain ⟨g', hg', hne⟩ := Finset.exists_mem_ne (by omega : 1 < (X j).card) g
  have := hE i j g' hg'
  rw [hi] at this
  exact le_trans (key _ (Finset.mem_erase.mpr ⟨fun e => hne e.symm, hg⟩)) this


