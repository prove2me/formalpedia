-- Prove2me | solution 1 for Scott1980.Neighborhood.genAtom_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:23:20.24065+00:00
-- url     : https://prove2.me/submissions/8a8eb5bc-d666-4dfa-8ee8-f4a98175e203

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution {β : Type*} (Z : ℕ → Set β) (M : Set β) {δ δ' : ℕ → Bool} {n : ℕ}
    (h : ∀ i < n, δ i = δ' i) : genAtom Z M δ n = genAtom Z M δ' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have hprev : genAtom Z M δ n = genAtom Z M δ' n := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    show genAtom Z M δ n ∩ _ = genAtom Z M δ' n ∩ _
    rw [hprev, hn]
end Scott1980.Neighborhood
