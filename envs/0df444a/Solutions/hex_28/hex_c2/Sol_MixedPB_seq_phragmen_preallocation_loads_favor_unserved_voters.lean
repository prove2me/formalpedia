-- Prove2me | solution 1 for MixedPB.seq_phragmen_preallocation_loads_favor_unserved_voters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:35:05.85636+00:00
-- url     : https://prove2.me/submissions/c84116a5-fc4d-4fa3-bf6a-87ed58e93b9f

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace PhragShiftAux

noncomputable def I0 : Instance 2 (Fin 3) where
  budget := 7 / 2
  approvals := fun i => if i = 0 then {0, 1} else {2}
  cost := ![2, 1, 3 / 2]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> norm_num
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma supp0 : supporters I0 0 = {0} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp1 : supporters I0 1 = {0} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp2 : supporters I0 2 = {1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]

lemma c0 : I0.cost 0 = 2 := rfl
lemma c1 : I0.cost 1 = 1 := rfl
lemma c2 : I0.cost 2 = 3 / 2 := rfl
lemma hB : I0.budget = 7 / 2 := rfl

lemma earned1 (ℓ : Fin 2 → ℝ) (s : ℝ) : phragmenEarned I0 ℓ 1 s = max 0 (s - ℓ 0) := by
  unfold phragmenEarned; rw [supp1, Finset.sum_singleton]
lemma earned2 (ℓ : Fin 2 → ℝ) (s : ℝ) : phragmenEarned I0 ℓ 2 s = max 0 (s - ℓ 1) := by
  unfold phragmenEarned; rw [supp2, Finset.sum_singleton]

lemma cost01 : costSet I0 {0, 1} = 3 := by
  unfold costSet; rw [Finset.sum_pair (by decide), c0, c1]; norm_num
lemma cost02 : costSet I0 {0, 2} = 7 / 2 := by
  unfold costSet; rw [Finset.sum_pair (by decide), c0, c2]; norm_num
lemma cost0 : costSet I0 {0} = 2 := by
  unfold costSet; rw [Finset.sum_singleton, c0]

lemma stop_only (ℓ : Fin 2 → ℝ) (S : Finset (Fin 3)) (ℓf : Fin 2 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenRun I0 I0.budget ℓ S ℓf T) (hno : ∀ q, ¬ AffordableAt I0 I0.budget S q) :
    T = S := by
  cases h with
  | stop _ _ _ => rfl
  | step _ _ _ _ p t haff _ _ _ => exact absurd haff (hno p)

lemma no_aff_01 : ∀ q, ¬ AffordableAt I0 I0.budget {0, 1} q := by
  intro q ⟨hq, hle⟩
  rw [cost01, hB] at hle
  fin_cases q
  · simp at hq
  · simp at hq
  · norm_num [I0] at hle

lemma no_aff_02 : ∀ q, ¬ AffordableAt I0 I0.budget {0, 2} q := by
  intro q ⟨hq, hle⟩
  rw [cost02, hB] at hle
  fin_cases q
  · simp at hq
  · norm_num [I0] at hle
  · simp at hq

lemma aff1 : AffordableAt I0 I0.budget {0} 1 := by
  refine ⟨by simp, ?_⟩; rw [cost0, c1, hB]; norm_num
lemma aff2 : AffordableAt I0 I0.budget {0} 2 := by
  refine ⟨by simp, ?_⟩; rw [cost0, c2, hB]; norm_num

/-- First-step analysis from `{0}`: the run is a single step buying `1` or `2`. -/
lemma first_step (ℓ : Fin 2 → ℝ) (ℓf : Fin 2 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenRun I0 I0.budget ℓ {0} ℓf T) :
    ∃ p t, AffordableAt I0 I0.budget {0} p ∧ phragmenEarned I0 ℓ p t = I0.cost p ∧
      (∀ q, AffordableAt I0 I0.budget {0} q → ∀ s < t, phragmenEarned I0 ℓ q s < I0.cost q) ∧
      T = insert p {0} := by
  generalize hS : ({0} : Finset (Fin 3)) = S at h
  cases h with
  | stop _ _ hstop =>
    exfalso
    subst hS
    rcases hstop with hex | hnone
    · have := hex 1 (by simp); rw [cost0, c1, hB] at this; norm_num at this
    · have := hnone 1 aff1; rw [supp1] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    subst hS
    refine ⟨p, t, haff, ht, hmin, ?_⟩
    have hp : p = 1 ∨ p = 2 := by
      obtain ⟨hp, _⟩ := haff
      fin_cases p
      · simp at hp
      · left; rfl
      · right; rfl
    rcases hp with rfl | rfl
    · exact stop_only _ _ _ _ hrest (by
        have : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
        rw [this]; exact no_aff_01) |>.trans (by decide)
    · exact stop_only _ _ _ _ hrest (by
        have : insert (2 : Fin 3) ({0} : Finset (Fin 3)) = {0, 2} := by decide
        rw [this]; exact no_aff_02) |>.trans (by decide)

end PhragShiftAux

open PhragShiftAux in
theorem solution :
    ∃ (I : Instance 2 (Fin 3)) (P₀ : Finset (Fin 3)) (π : Fin 2 → ℝ),
      (∀ i, 0 ≤ π i) ∧ ∑ i, π i = costSet I P₀ ∧
      (∀ Pstar, IsSeqPhragmenOutcome I I.budget (fun _ => 0) P₀ Pstar → Pstar = {0, 1}) ∧
      (∀ Pstar, IsSeqPhragmenOutcome I I.budget π P₀ Pstar → Pstar = {0, 2}) ∧
      (∀ p ∈ P₀, supporters I p = {0}) ∧ supporters I 1 = {0} ∧ supporters I 2 = {1} := by
  refine ⟨I0, {0}, ![2, 0], ?_, ?_, ?_, ?_, ?_, supp1, supp2⟩
  · intro i; fin_cases i <;> simp
  · rw [cost0, Fin.sum_univ_two]; simp
  · rintro Pstar ⟨ℓf, h⟩
    obtain ⟨p, t, haff, ht, hmin, rfl⟩ := first_step _ _ _ h
    have hp : p = 1 ∨ p = 2 := by
      obtain ⟨hp, _⟩ := haff
      fin_cases p
      · simp at hp
      · left; rfl
      · right; rfl
    rcases hp with rfl | rfl
    · decide
    · exfalso
      rw [earned2, c2] at ht
      have ht' : t = 3 / 2 := by
        rcases le_total 0 (t - 0) with h0 | h0
        · rw [max_eq_right h0] at ht; simp at ht; linarith
        · rw [max_eq_left h0] at ht; norm_num at ht
      have := hmin 1 aff1 1 (by rw [ht']; norm_num)
      rw [earned1, c1] at this
      norm_num at this
  · rintro Pstar ⟨ℓf, h⟩
    obtain ⟨p, t, haff, ht, hmin, rfl⟩ := first_step _ _ _ h
    have hp : p = 1 ∨ p = 2 := by
      obtain ⟨hp, _⟩ := haff
      fin_cases p
      · simp at hp
      · left; rfl
      · right; rfl
    rcases hp with rfl | rfl
    · exfalso
      rw [earned1, c1] at ht
      simp only [Matrix.cons_val_zero] at ht
      have ht' : t = 3 := by
        rcases le_total 0 (t - 2) with h0 | h0
        · rw [max_eq_right h0] at ht; linarith
        · rw [max_eq_left h0] at ht; norm_num at ht
      have := hmin 2 aff2 (3 / 2) (by rw [ht']; norm_num)
      rw [earned2, c2] at this
      simp only [Matrix.cons_val_one] at this
      norm_num at this
    · decide
  · intro p hp; rw [Finset.mem_singleton] at hp; subst hp; exact supp0
