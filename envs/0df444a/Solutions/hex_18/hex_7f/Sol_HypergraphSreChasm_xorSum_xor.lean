-- Prove2me | solution 1 for HypergraphSreChasm.xorSum_xor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:47:27.288541+00:00
-- url     : https://prove2.me/submissions/1668afc2-cdce-491e-b370-2ea962222614

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution {m : Nat} (f g : Fin m → Bool) :
    xorSum (fun i => xor (f i) (g i)) = xor (xorSum f) (xorSum g) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    cases f ⟨0, Nat.zero_lt_succ k⟩ <;> cases g ⟨0, Nat.zero_lt_succ k⟩ <;>
      cases xorSum (fun i => f i.succ) <;> cases xorSum (fun i => g i.succ) <;> rfl
