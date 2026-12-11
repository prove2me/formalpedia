-- Prove2me | solution 1 for TaoFinitaryISP.barrier_length_head_succ
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:18:07.809222+00:00
-- url     : https://prove2.me/submissions/d20f5569-2cee-4ef5-98ae-8b41580d0d7b

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Mathlib

open TaoFinitaryISP
open scoped InnerProductSpace ENNReal NNReal

namespace TaoAux_barrier_length_head_succ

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


end TaoAux_barrier_length_head_succ

open TaoAux_barrier_length_head_succ

theorem solution : IsBarrier {l | IsIncTuple l ∧ l.length = l.headD 0 + 1} := by
  refine ⟨fun l hl => hl.1, ?_, ?_⟩
  · intro N hN
    refine ⟨N 0 + 1, incTuple_ofFn hN (by omega), ?_⟩
    simp [List.ofFn_succ]
  · intro l hl m' hm' h
    obtain ⟨h1, h2⟩ := h
    have hlen : (l.take m').length = m' := by
      rw [List.length_take]
      omega
    have hm0 : m' ≠ 0 := by
      intro h0
      subst h0
      exact h1.1 (by simp)
    have hhead : (l.take m').headD 0 = l.headD 0 := by
      cases l with
      | nil => simp
      | cons a t =>
        cases m' with
        | zero => exact absurd rfl hm0
        | succ k => simp
    have h3 : l.length = l.headD 0 + 1 := hl.2
    rw [hlen, hhead] at h2
    omega
