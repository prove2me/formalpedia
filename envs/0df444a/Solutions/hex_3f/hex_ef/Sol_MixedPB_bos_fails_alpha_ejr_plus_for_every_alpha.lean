-- Prove2me | solution 1 for MixedPB.bos_fails_alpha_ejr_plus_for_every_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:30:30.879864+00:00
-- url     : https://prove2.me/submissions/998329d3-a6f3-4196-a285-c9d81276ee5b

import Theorems.hex_c8.hex_c5.Thm_MixedPB_exists_bos_outcome
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace BOSAlphaAux

noncomputable def I0 (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : Instance 3 (Fin 2) where
  budget := 3
  approvals := fun i => if i = 2 then {1} else {0}
  cost := ![3 - ε / 2, ε]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> simp <;> linarith
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

variable {ε : ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1}

lemma supp0 : supporters (I0 ε hε hε1) 0 = {0, 1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp1 : supporters (I0 ε hε hε1) 1 = {2} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma c0 : (I0 ε hε hε1).cost 0 = 3 - ε / 2 := rfl
lemma c1 : (I0 ε hε hε1).cost 1 = ε := rfl
lemma hB : (I0 ε hε hε1).budget = 3 := rfl

noncomputable def b0 (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : Fin 3 → ℝ :=
  fun _ => (I0 ε hε hε1).budget / (3 : ℕ)
lemma b0_eq (i : Fin 3) : b0 ε hε hε1 i = 1 := by simp only [b0, hB]; norm_num

lemma cost_empty : costSet (I0 ε hε hε1) ∅ = 0 := by simp [costSet]
lemma cost_0 : costSet (I0 ε hε hε1) {0} = 3 - ε / 2 := by
  unfold costSet; rw [Finset.sum_singleton, c0]

lemma stop_only (b : Fin 3 → ℝ) (S : Finset (Fin 2)) (bf : Fin 3 → ℝ) (T : Finset (Fin 2))
    (h : BOSRun (I0 ε hε hε1) (I0 ε hε hε1).budget b S bf T)
    (hno : ∀ q, ¬ AffordableAt (I0 ε hε hε1) (I0 ε hε hε1).budget S q) : T = S := by
  cases h with
  | stop _ _ _ => rfl
  | step _ _ _ _ p _ _ haff _ _ _ => exact absurd haff (hno p)

lemma no_aff_0 : ∀ q, ¬ AffordableAt (I0 ε hε hε1) (I0 ε hε hε1).budget {0} q := by
  intro q ⟨hq, hle⟩
  rw [cost_0, hB] at hle
  fin_cases q
  · simp at hq
  · simp only [I0, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hle
    linarith

lemma run_unique (bf : Fin 3 → ℝ) (T : Finset (Fin 2))
    (h : BOSRun (I0 ε hε hε1) (I0 ε hε hε1).budget (b0 ε hε hε1) ∅ bf T) : T = {0} := by
  generalize hS : (∅ : Finset (Fin 2)) = S at h
  generalize hb : b0 ε hε hε1 = b at h
  have aff1 : AffordableAt (I0 ε hε hε1) (I0 ε hε hε1).budget ∅ 1 :=
    ⟨by simp, by rw [cost_empty, c1, hB]; linarith⟩
  have aff0 : AffordableAt (I0 ε hε hε1) (I0 ε hε hε1).budget ∅ 0 :=
    ⟨by simp, by rw [cost_empty, c0, hB]; linarith⟩
  cases h with
  | stop _ _ hstop =>
    exfalso; subst hS; subst hb
    rcases hstop with hex | hnone
    · have := hex 1 (by simp); rw [cost_empty, c1, hB] at this; linarith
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
      have h1 : α * ε ≤ α * ρ * ε := by
        have := min_le_right (1 : ℝ) (α * ρ * ε); linarith
      have hρ1 : 1 ≤ ρ := by
        have : 0 < α * ε := mul_pos hα0 hε
        nlinarith
      have hc : 0 < 3 - ε / 2 := by linarith
      have hpair : BOSAffordable (I0 ε hε hε1) (b0 ε hε hε1) 0 (2 / (3 - ε / 2)) (1 / 2) := by
        refine ⟨by positivity, ?_, by norm_num, ?_⟩
        · rw [div_le_one hc]; linarith
        · rw [supp0, Finset.sum_pair (by decide), c0, b0_eq, b0_eq]
          have hne : (3 : ℝ) - ε / 2 ≠ 0 := hc.ne'
          have e : 2 / (3 - ε / 2) * (1 / 2) * (3 - ε / 2) = 1 := by
            rw [mul_comm (2 / (3 - ε / 2)) (1 / 2), mul_assoc, div_mul_cancel₀ _ hne]; norm_num
          have e2 : 2 / (3 - ε / 2) * (3 - ε / 2) = 2 := div_mul_cancel₀ _ hne
          rw [e, e2]; norm_num
      have := hmin 0 _ _ aff0 hpair
      have hr : (1 / 2 : ℝ) / (2 / (3 - ε / 2)) = (3 - ε / 2) / 4 := by field_simp; ring
      rw [hr] at this
      have hge : 1 ≤ ρ / α := by rw [le_div_iff₀ hα0]; nlinarith
      linarith

end BOSAlphaAux

open BOSAlphaAux in
theorem solution (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      ∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q → ¬ EJRPlus I α Q := by
  set ε := min α 1 with hεdef
  have hε : 0 < ε := lt_min hα one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεα : ε ≤ α := min_le_left _ _
  refine ⟨3, 2, I0 ε hε hε1, ?_, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := exists_bos_outcome (I0 ε hε hε1) (I0 ε hε hε1).budget (b0 ε hε hε1)
      (fun i => by rw [b0_eq]; norm_num) ∅
    exact ⟨Q, hQ⟩
  · rintro Q ⟨bf, h⟩ hejr
    have hQ := run_unique bf Q h
    subst hQ
    have hmem : (1 : Fin 2) ∈ commonApproved (I0 ε hε hε1) {2} \ {0} := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, by decide⟩
      rw [Finset.mem_singleton] at hi; subst hi; simp [I0]
    obtain ⟨i, hi, hlt⟩ := hejr {2} (Finset.singleton_nonempty _) 1 hmem
    rw [Finset.mem_singleton] at hi
    subst hi
    have hs : costSatisfaction (I0 ε hε hε1) 2 {0} = 0 := by
      unfold costSatisfaction costSet
      have : ({0} : Finset (Fin 2)) ∩ (I0 ε hε hε1).approvals 2 = ∅ := by
        ext q; fin_cases q <;> simp [I0]
      rw [this, Finset.sum_empty]
    rw [hs, c1, hB] at hlt
    norm_num at hlt
    linarith
