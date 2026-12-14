-- Prove2me | solution 2 for TaoFinitaryISP.barrier_length_ten
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T08:44:35.189744+00:00
-- url     : https://prove2.me/submissions/8103048c-6e5b-4d80-89bc-bd22e041b637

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
theorem solution : IsBarrier {l | IsIncTuple l ∧ l.length = 10} := by
  refine ⟨fun l hl => hl.1, fun N hN => ⟨10, isIncTuple_ofFn N hN 10 (by norm_num), by simp⟩, ?_⟩
  intro l hl m' hm' htake
  have h1 := htake.2
  have h2 := hl.2
  rw [List.length_take] at h1
  omega
