-- Prove2me | solution 1 for TaoFinitaryISP.barrier_length_ten
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:18:06.987247+00:00
-- url     : https://prove2.me/submissions/075b36e9-a6cc-4862-9e93-c90784dc43c4

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Mathlib

open TaoFinitaryISP
open scoped InnerProductSpace ENNReal NNReal

namespace TaoAux_barrier_length_ten

theorem incTuple_ofFn {N : ℕ → ℕ} (hN : IsIncSeq N) {m : ℕ} (hm : 0 < m) :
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
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact lt_of_lt_of_le hN.2 (hN.1.monotone (Nat.zero_le _))


end TaoAux_barrier_length_ten

open TaoAux_barrier_length_ten

theorem solution : IsBarrier {l | IsIncTuple l ∧ l.length = 10} := by
  refine ⟨fun l hl => hl.1, ?_, ?_⟩
  · intro N hN
    exact ⟨10, incTuple_ofFn hN (by norm_num), by simp⟩
  · intro l hl m' hm' h
    have h1 : (l.take m').length = 10 := h.2
    rw [List.length_take] at h1
    have h2 : l.length = 10 := hl.2
    omega
