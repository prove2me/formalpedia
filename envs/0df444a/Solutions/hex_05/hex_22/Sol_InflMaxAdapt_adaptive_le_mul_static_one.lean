-- Prove2me | solution 1 for InflMaxAdapt.adaptive_le_mul_static_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:55.109632+00:00
-- url     : https://prove2.me/submissions/c729e76f-9277-4ebd-9444-ff6348458d3e

import Mathlib
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern
import Definitions.hex_e8.hex_c0.Def_InflMaxAdapt_Static
import Definitions.hex_80.hex_13.Def_InflMaxAdapt_Adaptive
import Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP
import Theorems.hex_93.hex_07.Thm_InflMaxAdapt_arcValue_le_arcDP

open MeasureTheory

namespace IMAStat1
open InflMaxAdapt

variable {V : Type} [Fintype V] [DecidableEq V]

theorem arcDP_nonneg (p : V → V → ℝ) (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (m : ℕ)
    (W : Finset V) : 0 ≤ arcDP p m W := by
  induction m generalizing W with
  | zero => simp [arcDP]
  | succ m ih =>
    simp only [arcDP]
    split_ifs with hne
    · obtain ⟨v, hv⟩ := hne
      refine le_trans ?_ (Finset.le_sup' _ hv)
      exact Finset.sum_nonneg fun A _ =>
        mul_nonneg (FinBern.pw_nonneg (r := fun a : V × V => p a.1 a.2) (fun a => hp a.1 a.2) A)
          (ih _)
    · positivity

theorem static_nonneg (p : V → V → ℝ) (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (k : ℕ) :
    0 ≤ Static p k := by
  classical
  unfold Static
  refine le_trans ?_ (Finset.le_sup' (expInfluence p) (b := ∅) (by simp))
  unfold expInfluence
  refine Finset.sum_nonneg fun A _ => mul_nonneg ?_ (by positivity)
  exact FinBern.pw_nonneg (r := fun a : V × V => p a.1 a.2) (fun a => hp a.1 a.2) A

theorem arcNew_subset (A : Finset (V × V)) (W : Finset V) (v : V) :
    arcNew A W v ⊆ arcCascade A {v} := by
  unfold arcNew
  split_ifs
  · exact Finset.empty_subset _
  · intro w hw
    unfold arcCascade at hw ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨s, hs, hsw⟩ := hw
    exact ⟨s, hs, Relation.ReflTransGen.mono (fun a b hab => hab.1) _ _ hsw⟩

theorem arcDP_le (p : V → V → ℝ) (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (m : ℕ) (W : Finset V) :
    arcDP p m W ≤ W.card + m * Static p 1 := by
  have hS1 := static_nonneg p hp 1
  induction m generalizing W with
  | zero => simp [arcDP]
  | succ m ih =>
    simp only [arcDP]
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun v _ => ?_
      have hw : ∀ A, 0 ≤ arcWeight p A := fun A =>
        FinBern.pw_nonneg (r := fun a : V × V => p a.1 a.2) (fun a => hp a.1 a.2) A
      have hsum : ∑ A : Finset (V × V), arcWeight p A = 1 := FinBern.sum_pw _
      have hstep : ∀ A, arcWeight p A * arcDP p m (W ∪ arcNew A W v) ≤
          arcWeight p A * ((W.card : ℝ) + m * Static p 1) +
            arcWeight p A * ((arcCascade A {v}).card : ℝ) := by
        intro A
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ((ih _).trans ?_) (hw A)
        have h1 : ((W ∪ arcNew A W v).card : ℝ) ≤ W.card + (arcCascade A {v}).card := by
          have := (Finset.card_union_le W (arcNew A W v)).trans
            (Nat.add_le_add_left (Finset.card_le_card (arcNew_subset A W v)) _)
          exact_mod_cast this
        linarith
      have hexp : expInfluence p {v} ≤ Static p 1 := by
        unfold Static
        exact Finset.le_sup' (expInfluence p) (by simp)
      calc ∑ A, arcWeight p A * arcDP p m (W ∪ arcNew A W v)
          ≤ ∑ A, (arcWeight p A * ((W.card : ℝ) + m * Static p 1) +
              arcWeight p A * ((arcCascade A {v}).card : ℝ)) := Finset.sum_le_sum fun A _ => hstep A
        _ = ((W.card : ℝ) + m * Static p 1) + expInfluence p {v} := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]; rfl
        _ ≤ W.card + ((m + 1 : ℕ) : ℝ) * Static p 1 := by push_cast; linarith
    · have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Static p 1 := by positivity
      linarith

end IMAStat1

open IMAStat1 InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (k : ℕ) :
    Adaptive p k ≤ k * Static p 1 := by
  have h1 : Adaptive p k ≤ arcDP p k ∅ := by
    unfold Adaptive
    refine Real.sSup_le ?_ (arcDP_nonneg p hp k ∅)
    rintro r ⟨Ω, _, μ, _, π, hπ, rfl⟩
    exact arcValue_le_arcDP p hp μ π hπ
  have h2 := arcDP_le p hp k ∅
  simp only [Finset.card_empty, Nat.cast_zero, zero_add] at h2
  exact h1.trans h2
