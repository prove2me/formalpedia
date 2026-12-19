-- Prove2me | solution 1 for MixedPB.represented_voters_fraction_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:42:36.709322+00:00
-- url     : https://prove2.me/submissions/cf9db7e8-3004-45ec-9978-47d0433372b0

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Pstar P' : Finset P) :
    (0 ≤ ((Finset.univ.filter fun i => (I.approvals i ∩ Pstar).Nonempty).card : ℝ) / n ∧
      ((Finset.univ.filter fun i => (I.approvals i ∩ Pstar).Nonempty).card : ℝ) / n ≤ 1) ∧
    (Pstar ⊆ P' →
      ((Finset.univ.filter fun i => (I.approvals i ∩ Pstar).Nonempty).card : ℝ) / n ≤
        ((Finset.univ.filter fun i => (I.approvals i ∩ P').Nonempty).card : ℝ) / n) ∧
    (∀ p ∈ Pstar, ((supporters I p).card : ℝ) / n ≤
      ((Finset.univ.filter fun i => (I.approvals i ∩ Pstar).Nonempty).card : ℝ) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  refine ⟨⟨by positivity, ?_⟩, fun hsub => ?_, fun p hp => ?_⟩
  · rw [div_le_one hn]
    have := Finset.card_le_univ (Finset.univ.filter fun i => (I.approvals i ∩ Pstar).Nonempty)
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  · apply div_le_div_of_nonneg_right _ hn.le
    exact_mod_cast Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨q, hq⟩ := hi
      exact ⟨q, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq).1, hsub (Finset.mem_inter.mp hq).2⟩⟩)
  · apply div_le_div_of_nonneg_right _ hn.le
    exact_mod_cast Finset.card_le_card (fun i hi => by
      simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨p, Finset.mem_inter.mpr ⟨hi, hp⟩⟩)
