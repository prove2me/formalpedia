-- Prove2me | solution 1 for ComplexityUnpred.Catalytic.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:28:08.187922+00:00
-- url     : https://prove2.me/submissions/74a63f03-e531-4e67-aaa9-40262ee1dd2c

import Mathlib
import Definitions.hex_77.hex_d7.Def_ComplexityUnpred_Catalytic_Predictor

section
namespace ComplexityUnpred.Catalytic

theorem chk_lemma_2_5 {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (T : ι → (Fin n → Bool) → Bool) (ε : ℝ) (hε : 0 < ε)
    (S : Multiset (Fin n → Bool)) (hS : S ≠ 0) (hadv : testAdvFam S T < ε) :
    ∃ s ∈ S, famProb T s < 1 / 2 + ε := by
  by_contra hcon
  push Not at hcon
  have hN : (0 : ℝ) < S.card := by
    have : 0 < S.card := Multiset.card_pos.mpr hS
    exact_mod_cast this
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hi : ∀ i, (S.countP (fun s => T i s = true) : ℝ) < S.card * (1 / 2 + ε) := by
    intro i
    have h1 : testAdv S (T i) ≤ testAdvFam S T :=
      Finset.le_sup' (fun i => testAdv S (T i)) (Finset.mem_univ i)
    have h2 : probOn S (T i) - 1 / 2 ≤ testAdv S (T i) := le_max_right _ _
    have h3 : probOn S (T i) < 1 / 2 + ε := by linarith
    unfold probOn at h3
    rw [div_lt_iff₀ hN] at h3
    linarith
  have hdc : ∀ M : Multiset (Fin n → Bool), ∑ i, M.countP (fun s => T i s = true)
      = (M.map (fun s => (Finset.univ.filter (fun i => T i s = true)).card)).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      simp only [Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
      rw [add_comm]
      congr 1
      rw [Finset.card_filter]
  have h1 : ((∑ i, S.countP (fun s => T i s = true) : ℕ) : ℝ) < Fintype.card ι * (S.card * (1 / 2 + ε)) := by
    push_cast
    calc (∑ i, (S.countP (fun s => T i s = true) : ℝ)) < ∑ _i : ι, (S.card * (1 / 2 + ε) : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hi i)
      _ = _ := by simp
  have h2 : (S.card • ((Fintype.card ι : ℝ) * (1 / 2 + ε))) ≤
      (((S.map (fun s => (Finset.univ.filter (fun i => T i s = true)).card)).sum : ℕ) : ℝ) := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    have := Multiset.card_nsmul_le_sum (s := S.map (Nat.cast ∘ fun s => (Finset.univ.filter (fun i => T i s = true)).card : (Fin n → Bool) → ℝ))
      (a := (Fintype.card ι : ℝ) * (1 / 2 + ε)) (by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx
        have h := hcon s hs
        unfold famProb at h
        rw [le_div_iff₀ hι] at h
        simp only [Function.comp]
        linarith)
    simpa using this
  rw [← hdc S] at h2
  rw [nsmul_eq_mul] at h2
  nlinarith

end ComplexityUnpred.Catalytic
end

theorem solution : type_of% @ComplexityUnpred.Catalytic.chk_lemma_2_5 := @ComplexityUnpred.Catalytic.chk_lemma_2_5
