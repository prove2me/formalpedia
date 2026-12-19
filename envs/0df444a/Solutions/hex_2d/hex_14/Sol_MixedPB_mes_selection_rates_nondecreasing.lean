-- Prove2me | solution 1 for MixedPB.mes_selection_rates_nondecreasing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:21:11.878594+00:00
-- url     : https://prove2.me/submissions/4aca075d-44a5-4019-b077-90c6dd01315f

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p q : P) (ρ σ : ℝ)
    (hμ : ∀ r, 0 ≤ μ r) (hb : MESBudgetNonnegative s)
    (hsel : MESSelects I μ s p ρ)
    (hsel' : MESSelects I μ (mesNext I μ s p ρ) q σ) :
    ρ ≤ σ := by
  obtain ⟨⟨hρ0, -⟩, -⟩ := hsel.2.1
  obtain ⟨⟨hqt, hqfund⟩, ⟨⟨hσ0, hσeq⟩, -⟩, -⟩ := hsel'
  set t := mesNext I μ s p ρ with ht
  have hdec : ∀ i, t.remaining i ≤ s.remaining i := by
    intro i
    simp only [ht, mesNext]
    split_ifs
    · have : 0 ≤ min (s.remaining i) (ρ * μ p) := le_min (hb i) (mul_nonneg hρ0 (hμ p))
      linarith
    · exact le_rfl
  have hqs : q ∉ s.chosen := fun h => hqt (by simp [ht, mesNext, h])
  have hpur : MESPurchasable I s q := by
    refine ⟨hqs, le_trans hqfund ?_⟩
    unfold SupporterFunds
    exact Finset.sum_le_sum fun i _ => hdec i
  set h : ℝ → ℝ := fun x => ∑ i ∈ supporters I q, min (s.remaining i) (x * μ q) with hh
  have hcont : Continuous h := by rw [hh]; fun_prop
  have hcq := I.cost_pos q
  have h0 : h 0 = 0 := by
    rw [hh]; simp only [zero_mul]
    exact Finset.sum_eq_zero fun i _ => min_eq_right (hb i)
  have hσ : I.cost q ≤ h σ := by
    rw [← hσeq, hh]
    exact Finset.sum_le_sum fun i _ => min_le_min (hdec i) le_rfl
  -- the set of MES rates of q at s
  set R : Set ℝ := {x | 0 ≤ x ∧ h x = I.cost q} with hR
  obtain ⟨x, ⟨hx0, hxσ⟩, hhx⟩ :=
    intermediate_value_Icc hσ0 hcont.continuousOn ⟨by rw [h0]; exact hcq.le, hσ⟩
  have hRne : R.Nonempty := ⟨x, hx0, hhx⟩
  have hRbdd : BddBelow R := ⟨0, fun y hy => hy.1⟩
  have hRclosed : IsClosed R := by
    have : R = Set.Ici 0 ∩ h ⁻¹' {I.cost q} := by
      ext y; simp [hR]
    rw [this]
    exact isClosed_Ici.inter (isClosed_singleton.preimage hcont)
  have hmem := hRclosed.csInf_mem hRne hRbdd
  have hleast : IsLeastMESRate I μ s q (sInf R) := by
    refine ⟨⟨hmem.1, hmem.2⟩, fun y hy => csInf_le hRbdd ⟨hy.1, hy.2⟩⟩
  have h1 := hsel.2.2 q (sInf R) hpur hleast
  have h2 : sInf R ≤ x := csInf_le hRbdd ⟨hx0, hhx⟩
  linarith
