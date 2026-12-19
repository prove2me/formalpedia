-- Prove2me | solution 1 for MixedPB.seq_phragmen_uneven_cost_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:13:14.815393+00:00
-- url     : https://prove2.me/submissions/e88fbe5f-e0cf-4908-96ea-d92e5a394b1b

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace PhragUnevenAux

/-- Voter 0 approves `p₀` (cost 1/2) and `p₁` (cost 2); voter 1 approves only `p₁`. -/
noncomputable def I0 : Instance 2 (Fin 2) where
  budget := 5 / 2
  approvals := ![{0, 1}, {1}]
  cost := ![1 / 2, 2]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> simp
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma supp0 : supporters I0 0 = {0} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp1 : supporters I0 1 = {0, 1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma c0 : I0.cost 0 = 1 / 2 := rfl
lemma c1 : I0.cost 1 = 2 := rfl
lemma hB : I0.budget = 5 / 2 := rfl

lemma cost_e : costSet I0 ∅ = 0 := by simp [costSet]
lemma cost_0 : costSet I0 {0} = 1 / 2 := by unfold costSet; rw [Finset.sum_singleton, c0]

lemma aff0 : AffordableAt I0 I0.budget ∅ 0 := ⟨by simp, by rw [cost_e, c0, hB]; norm_num⟩
lemma aff1e : AffordableAt I0 I0.budget ∅ 1 := ⟨by simp, by rw [cost_e, c1, hB]; norm_num⟩
lemma aff1 : AffordableAt I0 I0.budget {0} 1 := ⟨by decide, by rw [cost_0, c1, hB]; norm_num⟩

lemma earned0 (ℓ : Fin 2 → ℝ) (t : ℝ) : phragmenEarned I0 ℓ 0 t = max 0 (t - ℓ 0) := by
  unfold phragmenEarned; rw [supp0, Finset.sum_singleton]
lemma earned1 (ℓ : Fin 2 → ℝ) (t : ℝ) :
    phragmenEarned I0 ℓ 1 t = max 0 (t - ℓ 0) + max 0 (t - ℓ 1) := by
  unfold phragmenEarned; rw [supp1, Finset.sum_pair (by decide)]

noncomputable abbrev ℓ1 : Fin 2 → ℝ := phragmenUpdate I0 (fun _ => 0) 0 (1 / 2)
lemma ℓ1_0 : phragmenUpdate I0 (fun _ => 0) 0 (1 / 2) 0 = 1 / 2 := by
  simp only [phragmenUpdate, supp0, Finset.mem_singleton, if_true]; norm_num
lemma ℓ1_1 : phragmenUpdate I0 (fun _ => 0) 0 (1 / 2) 1 = 0 := by
  simp [phragmenUpdate, supp0]

noncomputable abbrev ℓ2 : Fin 2 → ℝ := phragmenUpdate I0 ℓ1 1 (5 / 4)
lemma ℓ2_0 : ℓ2 0 = 5 / 4 := by
  simp only [ℓ2, ℓ1, phragmenUpdate, supp0, supp1, Finset.mem_insert, Finset.mem_singleton]
  norm_num
lemma ℓ2_1 : ℓ2 1 = 5 / 4 := by
  simp only [ℓ2, ℓ1, phragmenUpdate, supp0, supp1, Finset.mem_insert, Finset.mem_singleton]
  norm_num

lemma not_stop_e :
    ¬ (ExhaustiveAt I0 I0.budget ∅ ∨ ∀ q, AffordableAt I0 I0.budget ∅ q → supporters I0 q = ∅) := by
  rintro (hex | hnone)
  · have := hex 0 (by simp); rw [cost_e, c0, hB] at this; norm_num at this
  · have := hnone 0 aff0; rw [supp0] at this; simp at this

lemma not_stop_0 :
    ¬ (ExhaustiveAt I0 I0.budget {0} ∨
      ∀ q, AffordableAt I0 I0.budget {0} q → supporters I0 q = ∅) := by
  rintro (hex | hnone)
  · have := hex 1 (by decide); rw [cost_0, c1, hB] at this; norm_num at this
  · have := hnone 1 aff1; rw [supp1] at this; simp at this

/-- Second phase: from loads `ℓ1` and `{p₀}` the rule buys `p₁` at time `5/4` and stops. -/
lemma phase2 (ℓ : Fin 2 → ℝ) (hℓ0 : ℓ 0 = 1 / 2) (hℓ1 : ℓ 1 = 0) (ℓf : Fin 2 → ℝ)
    (T : Finset (Fin 2)) (h : SeqPhragmenRun I0 I0.budget ℓ {0} ℓf T) :
    T = {0, 1} ∧ ℓf 0 = 5 / 4 ∧ ℓf 1 = 5 / 4 := by
  cases h with
  | stop _ _ hstop => exact absurd hstop not_stop_0
  | step _ _ _ _ p t haff ht hmin hrest =>
    rcases (show p = 0 ∨ p = 1 by fin_cases p <;> simp) with rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) haff.1
    · rw [earned1, hℓ0, hℓ1, c1] at ht
      have htv : t = 5 / 4 := by
        rcases le_total 0 (t - 1 / 2) with h0 | h0
        · rw [max_eq_right h0, max_eq_right (by linarith : (0:ℝ) ≤ t - 0)] at ht; linarith
        · rw [max_eq_left h0] at ht
          rcases le_total 0 (t - 0) with h1 | h1
          · rw [max_eq_right h1] at ht; linarith
          · rw [max_eq_left h1] at ht; norm_num at ht
      subst htv
      cases hrest with
      | stop _ _ _ =>
        refine ⟨by decide, ?_, ?_⟩
        · simp only [phragmenUpdate, supp1, Finset.mem_insert, Finset.mem_singleton, true_or,
            if_true]; rw [hℓ0]; norm_num
        · simp only [phragmenUpdate, supp1, Finset.mem_insert, Finset.mem_singleton, or_true,
            if_true]; rw [hℓ1]; norm_num
      | step _ _ _ _ q _ haffq _ _ _ =>
        exfalso
        fin_cases q
        · exact haffq.1 (by decide)
        · exact haffq.1 (by decide)

lemma all_runs (ℓf : Fin 2 → ℝ) (T : Finset (Fin 2))
    (h : SeqPhragmenRun I0 I0.budget (fun _ => 0) ∅ ℓf T) :
    T = {0, 1} ∧ ℓf 0 = 5 / 4 ∧ ℓf 1 = 5 / 4 := by
  cases h with
  | stop _ _ hstop => exact absurd hstop not_stop_e
  | step _ _ _ _ p t haff ht hmin hrest =>
    rcases (show p = 0 ∨ p = 1 by fin_cases p <;> simp) with rfl | rfl
    · rw [earned0, c0] at ht
      have htv : t = 1 / 2 := by
        rcases le_total 0 (t - 0) with h0 | h0
        · rw [max_eq_right h0] at ht; linarith
        · rw [max_eq_left h0] at ht; norm_num at ht
      subst htv
      have hS : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by simp
      rw [hS] at hrest
      refine phase2 _ ?_ ?_ ℓf T hrest
      · simp only [phragmenUpdate, supp0, Finset.mem_singleton, if_true]; norm_num
      · simp [phragmenUpdate, supp0]
    · exfalso
      rw [earned1, c1] at ht
      have htv : t = 1 := by
        rcases le_total 0 (t - 0) with h0 | h0
        · rw [max_eq_right h0] at ht; linarith
        · rw [max_eq_left h0] at ht; norm_num at ht
      have hm := hmin 0 aff0 (1 / 2) (by rw [htv]; norm_num)
      rw [earned0, c0] at hm
      norm_num at hm

lemma run_exists : SeqPhragmenRun I0 I0.budget (fun _ => 0) ∅ ℓ2 {0, 1} := by
  refine SeqPhragmenRun.step _ _ _ _ 0 (1 / 2) aff0 ?_ ?_ ?_
  · rw [earned0, c0]; norm_num
  · intro q hq s hs
    fin_cases q
    · show phragmenEarned I0 _ 0 s < I0.cost 0
      rw [earned0, c0]
      rcases le_total 0 (s - 0) with h0 | h0
      · rw [max_eq_right h0]; linarith
      · rw [max_eq_left h0]; norm_num
    · show phragmenEarned I0 _ 1 s < I0.cost 1
      rw [earned1, c1]
      have : max 0 (s - 0) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
      linarith
  · have hS : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by simp
    rw [hS]
    refine SeqPhragmenRun.step _ _ _ _ 1 (5 / 4) aff1 ?_ ?_ ?_
    · rw [earned1, ℓ1_0, ℓ1_1, c1]; norm_num
    · intro q hq s hs
      fin_cases q
      · exact absurd (Finset.mem_singleton_self _) hq.1
      · show phragmenEarned I0 _ 1 s < I0.cost 1
        rw [earned1, ℓ1_0, ℓ1_1, c1]
        have h1 : max 0 (s - 1 / 2) < 3 / 4 := max_lt (by norm_num) (by linarith)
        have h2 : max 0 (s - 0) < 5 / 4 := max_lt (by norm_num) (by linarith)
        linarith
    · have hS2 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by decide
      rw [hS2]
      exact SeqPhragmenRun.stop _ _ (Or.inl (fun p hp => by
        exfalso; fin_cases p <;> simp at hp))

end PhragUnevenAux

open PhragUnevenAux in
theorem solution :
    ∃ I : Instance 2 (Fin 2),
      supporters I 0 = {0} ∧ supporters I 1 = {0, 1} ∧
      I.cost 0 = 1 / 2 ∧ I.cost 1 = 2 ∧ I.budget = 5 / 2 ∧
      (∃ ℓf Q, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf Q) ∧
      ∀ ℓf Q, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf Q →
        Q = {0, 1} ∧ ℓf 0 = 5 / 4 ∧ ℓf 1 = 5 / 4 := by
  exact ⟨I0, supp0, supp1, c0, c1, hB, ⟨_, _, run_exists⟩, all_runs⟩
