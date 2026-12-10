-- Prove2me | solution 1 for HypergraphSreChasm.xorSum_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:47:38.912528+00:00
-- url     : https://prove2.me/submissions/5332a67b-c701-44d5-9145-8462c97942b5

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD
import Theorems.hex_18.hex_7f.Thm_HypergraphSreChasm_xorSum_xor

open HypergraphSreChasm

theorem solution {m : Nat} (M : Fin m → Fin m → Bool) :
    xorSum (fun i => xorSum (fun j => M i j)) =
    xorSum (fun j => xorSum (fun i => M i j)) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum]
    rw [xorSum_xor, xorSum_xor]
    rw [ih (fun i j => M i.succ j.succ)]
    cases M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ <;>
      cases xorSum (fun j => M ⟨0, Nat.zero_lt_succ k⟩ j.succ) <;>
      cases xorSum (fun i => M i.succ ⟨0, Nat.zero_lt_succ k⟩) <;>
      cases xorSum (fun j => xorSum (fun i => M i.succ j.succ)) <;> rfl
