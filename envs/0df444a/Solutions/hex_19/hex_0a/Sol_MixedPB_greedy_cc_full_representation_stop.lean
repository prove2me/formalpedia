-- Prove2me | solution 1 for MixedPB.greedy_cc_full_representation_stop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:20:43.632486+00:00
-- url     : https://prove2.me/submissions/0844d554-813b-426f-9f22-5661b3822683

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P' : Finset P) :
    (((Finset.univ.filter fun i => (I.approvals i ∩ P').Nonempty).card : ℝ) / n = 1 ↔
      ∀ i, (I.approvals i ∩ P').Nonempty) ∧
    ((∀ i, (I.approvals i ∩ P').Nonempty) →
      ∀ p, ((supporters I p).filter fun i => I.approvals i ∩ P' = ∅).card = 0) := by
  classical
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp I.n_pos)
  refine ⟨?_, fun hall p => ?_⟩
  · rw [div_eq_one_iff_eq hn]
    constructor
    · intro h i
      have hc : (Finset.univ.filter fun i => (I.approvals i ∩ P').Nonempty).card =
          (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast h
      have := Finset.eq_univ_of_card _ (by rw [hc, Finset.card_univ])
      have hi : i ∈ Finset.univ.filter fun i => (I.approvals i ∩ P').Nonempty := by
        rw [this]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    · intro h
      rw [Finset.filter_true_of_mem (fun i _ => h i), Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    have := hall i
    rw [hi] at this
    exact Finset.not_nonempty_empty this
