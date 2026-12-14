-- Prove2me | solution 2 for TaoFinitaryISP.barrier_length_head_succ
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T08:43:51.034771+00:00
-- url     : https://prove2.me/submissions/3ae71955-5e0c-42e3-998d-a21c2c966b30

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

lemma isIncTuple_ofFn (N : ℕ → ℕ) (hN : IsIncSeq N) (m : ℕ) (hm : 0 < m) :
    IsIncTuple (List.ofFn fun i : Fin m => N i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact hN.1 hij
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact lt_of_lt_of_le hN.2 (hN.1.monotone (Nat.zero_le _))

end TaoFinitaryISP

open TaoFinitaryISP in
theorem solution :
    IsBarrier {l | IsIncTuple l ∧ l.length = l.headD 0 + 1} := by
  refine ⟨fun l hl => hl.1, fun N hN => ⟨N 0 + 1, isIncTuple_ofFn N hN _ (by omega), ?_⟩, ?_⟩
  · simp [List.ofFn_succ]
  · intro l hl m' hm' htake
    obtain ⟨⟨hne, -, -⟩, hlen⟩ := hl
    obtain ⟨⟨hne', -, -⟩, hlen'⟩ := htake
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    cases m' with
    | zero => exact hne' rfl
    | succ k =>
      simp only [List.take_succ_cons, List.headD_cons, List.length_cons, List.length_take] at hlen hlen' hm'
      omega
