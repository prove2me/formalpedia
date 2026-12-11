-- Prove2me | solution 1 for ModPHammingCapacity.hamDistVec_compl_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:17:00.656277+00:00
-- url     : https://prove2.me/submissions/a1e2eca0-7266-4541-88e4-f33a107ec640

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution : ∀ {n : Nat} (x y : Fin n → Bool),
    hamDistVec (bitComplVec x) y + hamDistVec x y = n
  | 0, _, _ => rfl
  | n + 1, x, y => by
      have ih := solution (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)
      have hb : ∀ a b : Bool,
          (if (!a) != b then (1 : Nat) else 0) + (if a != b then 1 else 0) = 1 := by
        intro a b; cases a <;> cases b <;> rfl
      have h0 := hb (x ⟨0, Nat.zero_lt_succ n⟩) (y ⟨0, Nat.zero_lt_succ n⟩)
      change ((if (!x ⟨0, Nat.zero_lt_succ n⟩) != y ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
              hamDistVec (bitComplVec (fun i : Fin n => x i.succ)) (fun i : Fin n => y i.succ)) +
             ((if x ⟨0, Nat.zero_lt_succ n⟩ != y ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
              hamDistVec (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)) = n + 1
      omega
