-- Prove2me | solution 2 for DiamondRigidity.sumFin_lt_of_le_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:43:35.73723+00:00
-- url     : https://prove2.me/submissions/d910bd28-9ccb-41d2-b731-109d53632c23

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_90.hex_c9.Thm_DiamondRigidity_sumFin_le_of_le

open DiamondRigidity DiamondRigidity.Poset

theorem solution : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → (∃ i, f i < g i) → sumFin n f < sumFin n g
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, g, hle, ⟨i, hilt⟩ => by
    simp only [sumFin]
    by_cases hi : i.val = n
    · have hi' : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      subst hi'
      have hrest := sumFin_le_of_le (n := n)
        (f := fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (g := fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      omega
    · have ilt : i.val < n := by omega
      have hhead := hle ⟨n, Nat.lt_succ_self n⟩
      have hrest := solution (n := n)
        (f := fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (g := fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        ⟨⟨i.val, ilt⟩, hilt⟩
      omega
