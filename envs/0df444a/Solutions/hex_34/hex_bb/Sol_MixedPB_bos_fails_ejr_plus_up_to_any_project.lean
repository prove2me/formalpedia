-- Prove2me | solution 1 for MixedPB.bos_fails_ejr_plus_up_to_any_project
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:45:22.6238+00:00
-- url     : https://prove2.me/submissions/4ad760b2-a661-47db-8107-d8a2f01d000d

import Theorems.hex_c8.hex_c5.Thm_MixedPB_exists_bos_outcome
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace BOSEJRAux

noncomputable def I0 : Instance 3 (Fin 2) where
  budget := 6
  approvals := fun i => if i = 2 then {1} else {0}
  cost := ![5, 2]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> norm_num
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma supp0 : supporters I0 0 = {0, 1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp1 : supporters I0 1 = {2} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]

lemma c0 : I0.cost 0 = 5 := rfl
lemma c1 : I0.cost 1 = 2 := rfl
lemma hB : I0.budget = 6 := rfl

noncomputable def b0 : Fin 3 → ℝ := fun _ => I0.budget / (3 : ℕ)
lemma b0_eq (i : Fin 3) : b0 i = 2 := by simp only [b0, hB]; norm_num

lemma cost_empty : costSet I0 ∅ = 0 := by simp [costSet]
lemma cost_0 : costSet I0 {0} = 5 := by unfold costSet; rw [Finset.sum_singleton, c0]

lemma stop_only (b : Fin 3 → ℝ) (S : Finset (Fin 2)) (bf : Fin 3 → ℝ) (T : Finset (Fin 2))
    (h : BOSRun I0 I0.budget b S bf T) (hno : ∀ q, ¬ AffordableAt I0 I0.budget S q) :
    T = S := by
  cases h with
  | stop _ _ _ => rfl
  | step _ _ _ _ p _ _ haff _ _ _ => exact absurd haff (hno p)

lemma no_aff_0 : ∀ q, ¬ AffordableAt I0 I0.budget {0} q := by
  intro q ⟨hq, hle⟩
  rw [cost_0, hB] at hle
  fin_cases q
  · simp at hq
  · norm_num [I0] at hle

lemma run_unique (bf : Fin 3 → ℝ) (T : Finset (Fin 2))
    (h : BOSRun I0 I0.budget b0 ∅ bf T) : T = {0} := by
  generalize hS : (∅ : Finset (Fin 2)) = S at h
  generalize hb : b0 = b at h
  have aff1 : AffordableAt I0 I0.budget ∅ 1 := ⟨by simp, by rw [cost_empty, c1, hB]; norm_num⟩
  have aff0 : AffordableAt I0 I0.budget ∅ 0 := ⟨by simp, by rw [cost_empty, c0, hB]; norm_num⟩
  cases h with
  | stop _ _ hstop =>
    exfalso; subst hS; subst hb
    rcases hstop with hex | hnone
    · have := hex 1 (by simp); rw [cost_empty, c1, hB] at this; norm_num at this
    · have := hnone 1 aff1 2 (by rw [supp1]; simp)
      rw [b0_eq] at this; norm_num at this
  | step _ _ _ _ p α ρ haff hbos hmin hrest =>
    subst hS; subst hb
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    rcases hp with rfl | rfl
    · have : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by decide
      rw [this] at hrest
      exact stop_only _ _ _ _ hrest no_aff_0
    · exfalso
      obtain ⟨hα0, hα1, hρ, heq⟩ := hbos
      rw [supp1, Finset.sum_singleton, c1, b0_eq] at heq
      have h1 : 2 * α ≤ α * ρ * 2 := by
        have := min_le_right (2 : ℝ) (α * ρ * 2); linarith
      have hρ1 : 1 ≤ ρ := by nlinarith
      have hpair : BOSAffordable I0 b0 0 (4 / 5) (1 / 2) := by
        refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
        rw [supp0, Finset.sum_pair (by decide), c0, b0_eq, b0_eq]; norm_num
      have := hmin 0 (4 / 5) (1 / 2) aff0 hpair
      have hge : 1 ≤ ρ / α := by rw [le_div_iff₀ hα0]; nlinarith
      norm_num at this
      linarith

end BOSEJRAux

open BOSEJRAux in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      ∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q → ¬ EJRPlus I 1 Q := by
  refine ⟨3, 2, I0, ?_, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := exists_bos_outcome I0 I0.budget b0 (fun i => by rw [b0_eq]; norm_num) ∅
    exact ⟨Q, hQ⟩
  · rintro Q ⟨bf, h⟩ hejr
    have hQ := run_unique bf Q h
    subst hQ
    have hmem : (1 : Fin 2) ∈ commonApproved I0 {2} \ {0} := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, by decide⟩
      rw [Finset.mem_singleton] at hi; subst hi; simp [I0]
    obtain ⟨i, hi, hlt⟩ := hejr {2} (Finset.singleton_nonempty _) 1 hmem
    rw [Finset.mem_singleton] at hi
    subst hi
    have hs : costSatisfaction I0 2 {0} = 0 := by
      unfold costSatisfaction costSet
      have : ({0} : Finset (Fin 2)) ∩ I0.approvals 2 = ∅ := by
        ext q; fin_cases q <;> simp [I0]
      rw [this, Finset.sum_empty]
    rw [hs, c1, hB] at hlt
    norm_num at hlt
