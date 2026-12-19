-- Prove2me | solution 1 for MixedPB.mes_rate_threshold_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:10:59.294844+00:00
-- url     : https://prove2.me/submissions/6a920fac-5f83-4d07-8cc0-91f986ccfd14

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB.MESThreshold

open MixedPB
open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- If supporters can pay `c(p)` at per-unit rate `x`, some MES rate for `p` lies in `[0, x]`. -/
theorem thr_exists_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (x : ℝ)
    (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p)) :
    ∃ ρ, ρ ≤ x ∧ MESRate I μ s p ρ := by
  have hc : ContinuousOn (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p))
      (Set.Icc 0 x) := by
    apply Continuous.continuousOn
    exact continuous_finsetSum _ (fun i _ => continuous_const.min
      (continuous_id.mul continuous_const))
  have h0 : (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p)) 0 ≤ I.cost p := by
    have : ∀ i ∈ supporters I p, min (s.remaining i) (0 * μ p) = 0 := by
      intro i _; rw [zero_mul]; exact min_eq_right (hr i)
    simp only
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    exact (I.cost_pos p).le
  obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc hx hc ⟨h0, hf⟩
  exact ⟨ρ, h2, h1, h3⟩

/-- Existence of the least MES rate, bounded by any rate at which supporters can pay. -/
theorem thr_exists_least_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P)
    (x : ℝ) (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p)) :
    ∃ σ, IsLeastMESRate I μ s p σ ∧ σ ≤ x := by
  obtain ⟨ρ0, hle, hrate⟩ := thr_exists_rate_le I μ s p x hx hr hf
  set S : Set ℝ := {ρ | MESRate I μ s p ρ} with hS
  have hne : S.Nonempty := ⟨ρ0, hrate⟩
  have hbdd : BddBelow S := ⟨0, fun ρ h => h.1⟩
  have hclosed : IsClosed S := by
    have : S = {ρ : ℝ | 0 ≤ ρ} ∩
        (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p)) ⁻¹' {I.cost p} := by
      ext ρ; simp [hS, MESRate]
    rw [this]
    refine (isClosed_le continuous_const continuous_id).inter (isClosed_singleton.preimage ?_)
    exact continuous_finsetSum _ (fun i _ => continuous_const.min
      (continuous_id.mul continuous_const))
  refine ⟨sInf S, ⟨hclosed.csInf_mem hne hbdd, fun q hq => csInf_le hbdd hq⟩, ?_⟩
  exact (csInf_le hbdd hrate).trans hle


theorem vs_insert (I : Instance n P) (μ : P → ℝ) (i : Fin n) (S : Finset P) (p : P)
    (hp : p ∉ S) :
    voterSatisfaction I μ i (insert p S) =
      voterSatisfaction I μ i S + (if p ∈ I.approvals i then μ p else 0) := by
  unfold voterSatisfaction
  rw [Finset.sum_insert hp, add_comm]

theorem vs_mono (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 ≤ μ q) (i : Fin n)
    {S T : Finset P} (h : S ⊆ T) :
    voterSatisfaction I μ i S ≤ voterSatisfaction I μ i T := by
  unfold voterSatisfaction
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun q _ _ => by split_ifs <;> simp [hμ q])

theorem run_chosen_mono (I : Instance n P) (μ : P → ℝ) {s u : MESState n P}
    (h : MESRun I μ s u) : s.chosen ⊆ u.chosen := by
  induction h with
  | refl s => exact subset_rfl
  | step s t u p ρ _ ht _ ih =>
    subst ht
    exact (Finset.subset_insert p s.chosen).trans ih

theorem potential (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 ≤ μ q) (p : P) (ρ : ℝ)
    (hρ : 0 ≤ ρ) {s u : MESState n P} (hrun : MESRun I μ s u) :
    (∀ i, 0 ≤ s.remaining i) → MESTerminal I u → p ∉ u.chosen →
      ∑ i ∈ supporters I p, min (max 0 (s.remaining i - ρ *
        (voterSatisfaction I μ i u.chosen - voterSatisfaction I μ i s.chosen))) (ρ * μ p)
        < I.cost p := by
  induction hrun with
  | refl s =>
    intro hr hterm hp
    have h1 : ∀ i ∈ supporters I p, min (max 0 (s.remaining i - ρ *
        (voterSatisfaction I μ i s.chosen - voterSatisfaction I μ i s.chosen))) (ρ * μ p)
          ≤ s.remaining i := by
      intro i _
      rw [sub_self, mul_zero, sub_zero, max_eq_right (hr i)]
      exact min_le_left _ _
    exact lt_of_le_of_lt (Finset.sum_le_sum h1) (hterm p hp)
  | step s t u p' σ hsel ht hrest ih =>
    intro hr hterm hp
    have hrt : ∀ i, 0 ≤ t.remaining i := by
      intro i; rw [ht]; simp only [mesNext]
      split_ifs
      · linarith [min_le_left (s.remaining i) (σ * μ p')]
      · exact hr i
    have hIH := ih hrt hterm hp
    have hp's : p' ∉ s.chosen := hsel.1.1
    have hdu : ∀ i, voterSatisfaction I μ i t.chosen ≤ voterSatisfaction I μ i u.chosen :=
      fun i => vs_mono I μ hμ i (run_chosen_mono I μ hrest)
    rcases le_or_gt σ ρ with hσ | hσ
    · -- cheap step: the potential can only increase
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hIH
      apply min_le_min_right
      apply max_le_max_left
      have htc : t.chosen = insert p' s.chosen := by rw [ht]; rfl
      rw [htc, vs_insert I μ i s.chosen p' hp's]
      have hpay : s.remaining i - t.remaining i ≤
          ρ * (if p' ∈ I.approvals i then μ p' else 0) := by
        rw [ht]; simp only [mesNext]
        by_cases hi : i ∈ supporters I p'
        · rw [if_pos hi]
          have hap : p' ∈ I.approvals i := by
            simp [supporters] at hi; exact hi
          rw [if_pos hap]
          have h1 := min_le_right (s.remaining i) (σ * μ p')
          have h2 : σ * μ p' ≤ ρ * μ p' := mul_le_mul_of_nonneg_right hσ (hμ p')
          linarith
        · rw [if_neg hi, sub_self]
          split_ifs <;> nlinarith [hμ p']
      linarith
    · -- expensive step: p is not affordable at rate ρ
      by_contra hcon
      push_neg at hcon
      have hps : p ∉ s.chosen := fun h => hp (run_chosen_mono I μ
        (MESRun.step s t u p' σ hsel ht hrest) h)
      have hle : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p) := by
        refine hcon.trans (Finset.sum_le_sum fun i _ => ?_)
        apply min_le_min_right
        refine max_le (hr i) ?_
        have hd : 0 ≤ voterSatisfaction I μ i u.chosen - voterSatisfaction I μ i s.chosen :=
          sub_nonneg.2 (vs_mono I μ hμ i (run_chosen_mono I μ
            (MESRun.step s t u p' σ hsel ht hrest)))
        nlinarith
      obtain ⟨σp, hleast, hσp⟩ := thr_exists_least_rate_le I μ s p ρ hρ hr hle
      have hpur : MESPurchasable I s p := by
        refine ⟨hps, hle.trans ?_⟩
        unfold SupporterFunds
        exact Finset.sum_le_sum fun i _ => min_le_left _ _
      have := hsel.2.2 p σp hpur hleast
      linarith

end MixedPB.MESThreshold

open MixedPB MixedPB.MESThreshold in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 ≤ μ q) (P₀ : Finset P) (b : Fin n → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (u : MESState n P) (hrun : MESRun I μ ⟨P₀, b⟩ u)
    (hterm : MESTerminal I u) (p : P) (hp : p ∉ u.chosen) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∑ i ∈ supporters I p, min (max 0 (b i - ρ *
      (voterSatisfaction I μ i u.chosen - voterSatisfaction I μ i P₀))) (ρ * μ p)
      < I.cost p :=
  potential I μ hμ p ρ hρ hrun hb0 hterm hp
