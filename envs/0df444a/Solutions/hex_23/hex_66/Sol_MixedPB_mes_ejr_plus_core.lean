-- Prove2me | solution 1 for MixedPB.mes_ejr_plus_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:25:34.890226+00:00
-- url     : https://prove2.me/submissions/9cff0a20-baf0-4786-8088-e394ffbf823e

import Theorems.hex_bf.hex_c2.Thm_MixedPB_mes_run_monotone
import Theorems.hex_4f.hex_31.Thm_MixedPB_least_mes_rate_le_of_group_funds
import Theorems.hex_63.hex_a7.Thm_MixedPB_mes_run_split_first_expensive

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (b : Fin n → ℝ) (β : ℝ)
    (hb : ∀ i, β ≤ b i) (hb0 : ∀ i, 0 ≤ b i)
    (u : MESState n P) (hrun : MESRun I I.cost ⟨P₀, b⟩ u) (hterm : MESTerminal I u)
    (p : P) (hp : p ∉ u.chosen) (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (hN' : N' ⊆ supporters I p)
    (hviol : ∀ i ∈ N', voterSatisfaction I I.cost i u.chosen - voterSatisfaction I I.cost i P₀ +
      I.cost p ≤ (N'.card : ℝ) * β) : False := by
  have hμ : ∀ q, 0 ≤ I.cost q := fun q => (I.cost_pos q).le
  have hk : (0 : ℝ) < N'.card := by exact_mod_cast hne.card_pos
  set τ : ℝ := 1 / (N'.card : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτc : τ * I.cost p * N'.card = I.cost p := by rw [hτ]; field_simp
  -- satisfaction is monotone in the chosen set
  have hsatmono : ∀ (i : Fin n) (S T : Finset P), S ⊆ T →
      voterSatisfaction I I.cost i S ≤ voterSatisfaction I I.cost i T := by
    intro i S T hST
    exact Finset.sum_le_sum_of_subset_of_nonneg hST fun q _ _ => by split_ifs <;> simp [hμ q]
  -- a state whose budgets dropped by at most τ per unit of gain (bounded by the final gain)
  -- leaves every member of N' at least c(p)/|N'|
  have hfund : ∀ r : Fin n → ℝ, ∀ X : Finset P,
      (∀ i, b i - r i ≤ τ * (voterSatisfaction I I.cost i X - voterSatisfaction I I.cost i P₀)) →
      X ⊆ u.chosen → ∀ i ∈ N', τ * I.cost p ≤ r i := by
    intro r X hr hX i hi
    have h1 := hr i
    have h2 := hsatmono i X u.chosen hX
    have h3 := hviol i hi
    have h4 := hb i
    have hgain : τ * (voterSatisfaction I I.cost i X - voterSatisfaction I I.cost i P₀) ≤
        τ * ((N'.card : ℝ) * β - I.cost p) := by
      apply mul_le_mul_of_nonneg_left _ hτ0; linarith
    have : τ * ((N'.card : ℝ) * β - I.cost p) = β - τ * I.cost p := by
      rw [hτ]; field_simp
    linarith
  have hgroup : ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i) → (∀ i ∈ N', τ * I.cost p ≤ r i) →
      I.cost p ≤ ∑ i ∈ supporters I p, r i := by
    intro r hr0 hr
    have h1 : (N'.card : ℝ) * (τ * I.cost p) ≤ ∑ i ∈ N', r i := by
      have := Finset.card_nsmul_le_sum N' r (τ * I.cost p) hr
      simpa [nsmul_eq_mul] using this
    have h2 : ∑ i ∈ N', r i ≤ ∑ i ∈ supporters I p, r i :=
      Finset.sum_le_sum_of_subset_of_nonneg hN' fun i _ _ => hr0 i
    nlinarith
  obtain ⟨-, -, hu0⟩ := MixedPB.mes_run_monotone I I.cost hμ _ u hrun hb0
  rcases MixedPB.mes_run_split_first_expensive I I.cost hμ τ _ u hrun with hall |
    ⟨t, p', ρ, hst, htu, hsel, hlt, hsp⟩
  · have := hgroup u.remaining hu0 (hfund u.remaining u.chosen hall subset_rfl)
    exact absurd (hterm p hp) (not_lt.2 this)
  · obtain ⟨-, -, ht0⟩ := MixedPB.mes_run_monotone I I.cost hμ _ t hst hb0
    obtain ⟨htsub, -, -⟩ := MixedPB.mes_run_monotone I I.cost hμ t u htu ht0
    have hft := hfund t.remaining t.chosen hsp htsub
    have hpt : p ∉ t.chosen := fun h => hp (htsub h)
    obtain ⟨σ, hσ, hστ⟩ := MixedPB.least_mes_rate_le_of_group_funds I I.cost t p (hμ p) ht0
      N' hN' τ hτ0 hft (by nlinarith)
    have hpurch : MESPurchasable I t p := ⟨hpt, hgroup t.remaining ht0 hft⟩
    have := hsel.2.2 p σ hpurch hσ
    linarith
