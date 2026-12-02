-- Prove2me | solution 1 for StochMatchQuery.Union.claim_6_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:38:12.981402+00:00
-- url     : https://prove2.me/submissions/5a81342b-bcba-4213-bd93-c705bf12a7cf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_89.hex_75.Def_StochMatchQuery_Union_Round
import Definitions.hex_0a.hex_4b.Def_StochMatchQuery_Union_Thresholds
import Theorems.hex_4d.hex_15.Thm_StochMatchQuery_Union_lemma_2_1

section
open MeasureTheory ProbabilityTheory ProphetMatchingEFGT

namespace StochMatchQuery.Union
noncomputable section
open Classical

namespace Dev.C62

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mass_nonneg (p : Edge G → ℝ) (hp : ∀ e, 0 < p e ∧ p e ≤ 1) (S : Realization G) :
    0 ≤ realizationMass G p S := by
  unfold realizationMass
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact (hp e).1.le
  · linarith [(hp e).2]

theorem marginal_nonneg {w : Edge G → ℝ} (p : Edge G → ℝ) (hp : ∀ e, 0 < p e ∧ p e ≤ 1)
    (s : Selector G w) (e : Edge G) : 0 ≤ marginal G p s e := by
  unfold marginal
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg (mass_nonneg p hp a)
  unfold ind; split_ifs <;> norm_num

end Dev.C62

open Dev.C62 in
theorem chk_claim_6_2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p w : Edge G → ℝ)
    (hne : (Finset.univ : Realization G).Nonempty)
    (s : Selector G w) (r : ℕ) (N : Realization G) (actual : Ω → Realization G)
    (samples : Ω → Fin r → Realization G) (M : Ω → Realization G) (A : Ω → Finset V)
    (h beta K b : ℝ)
    (H : NonCrucialData G μ p w s r N actual samples M A h beta K b) : ∀ e ∈ N,
    coefficient G μ p s r A e ≤ kappa h beta/2 ∧ kappa h beta/2 ≤ h/4 := by
  intro e heN
  obtain ⟨hh0, hh1⟩ := H.h_bounds
  obtain ⟨hb0, hb1⟩ := H.beta_bounds
  have hκ : 0 < kappa h beta := by unfold kappa; positivity
  have hκle : kappa h beta / 2 ≤ h / 4 := by
    unfold kappa
    have h2 : h^2 ≤ 1/100 := by nlinarith
    have b2 : beta^2 ≤ 1/100 := by nlinarith
    have : h^3 * beta^2 ≤ h * (1/100) * (1/100) := by
      have : h^3 * beta^2 = h * h^2 * beta^2 := by ring
      rw [this]
      have h3 : 0 ≤ h * h^2 := by positivity
      calc h * h^2 * beta^2 ≤ h * h^2 * (1/100) := by gcongr
        _ ≤ h * (1/100) * (1/100) := by
          have : h * h^2 * (1/100) = h * (h^2) * (1/100) := rfl
          nlinarith
    linarith
  refine ⟨?_, hκle⟩
  have hpe := H.p_bounds e
  have hm0 := marginal_nonneg p H.p_bounds s e
  have hP : beta^2 ≤ pairAvailability G μ A e := H.pair_floor e heN
  have hPpos : 0 < pairAvailability G μ A e := lt_of_lt_of_le (by positivity) hP
  have hsb := H.samples_bound e
  have hr : 6 ≤ (r : ℝ) * (kappa h beta * beta^2 * p e) := by
    have hpos : 0 < kappa h beta * beta^2 * p e := by have := hpe.1; positivity
    rw [div_le_iff₀ hpos] at hsb; linarith
  have hq0 : 0 ≤ queryProbability G p s r e := by
    unfold queryProbability
    apply Finset.sum_nonneg; intro sm _
    apply mul_nonneg
    · unfold sampleMass
      apply Finset.prod_nonneg; intro j _; exact mass_nonneg p H.p_bounds _
    · unfold ind; split_ifs <;> norm_num
  have hq := (lemma_2_1 G w p H.weights H.p_bounds s r).1 e
  unfold coefficient
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm]; simp; linarith
  have hthr := H.threshold e heN
  have hb2 : b ≤ kappa h beta * beta^2 / 6 := le_trans H.b_bound (min_le_left _ _)
  have hmp : marginal G p s e ≤ b * p e := by
    rw [div_le_iff₀ hpe.1] at hthr; exact hthr
  have hrpos : 0 < (r : ℝ) := by
    by_contra hcon
    have : (r : ℝ) ≤ 0 := not_lt.1 hcon
    have hpos : 0 < kappa h beta * beta^2 * p e := by have := hpe.1; positivity
    nlinarith
  rcases le_total (1/3 : ℝ) ((r : ℝ) * marginal G p s e / 3) with hc | hc
  · have hq3 : 1/3 ≤ queryProbability G p s r e := le_trans (by rw [min_eq_left hc]) hq
    have hqpos : 0 < queryProbability G p s r e := by linarith
    rw [div_le_iff₀ (by have := hpe.1; positivity)]
    have : marginal G p s e ≤ kappa h beta / 2 * (p e * queryProbability G p s r e * pairAvailability G μ A e) := by
      have h1 : p e * (1/3) * beta^2 ≤ p e * queryProbability G p s r e * pairAvailability G μ A e := by
        have := hpe.1
        calc p e * (1/3) * beta^2 ≤ p e * queryProbability G p s r e * beta^2 := by gcongr
          _ ≤ _ := by gcongr
      have h2 : marginal G p s e ≤ kappa h beta / 2 * (p e * (1/3) * beta^2) := by
        calc marginal G p s e ≤ b * p e := hmp
          _ ≤ (kappa h beta * beta^2 / 6) * p e := by gcongr; exact hpe.1.le
          _ = _ := by ring
      calc _ ≤ _ := h2
        _ ≤ _ := by gcongr
    exact this
  · have hq3 : (r : ℝ) * marginal G p s e / 3 ≤ queryProbability G p s r e := le_trans (by rw [min_eq_right hc]) hq
    have hqpos : 0 < queryProbability G p s r e := lt_of_lt_of_le (by positivity) hq3
    rw [div_le_iff₀ (by have := hpe.1; positivity)]
    have h1 : p e * ((r : ℝ) * marginal G p s e / 3) * beta^2 ≤ p e * queryProbability G p s r e * pairAvailability G μ A e := by
      have := hpe.1
      calc p e * ((r : ℝ) * marginal G p s e / 3) * beta^2 ≤ p e * queryProbability G p s r e * beta^2 := by gcongr
        _ ≤ _ := by gcongr
    calc marginal G p s e ≤ kappa h beta / 2 * (p e * ((r : ℝ) * marginal G p s e / 3) * beta^2) := by
          have : kappa h beta / 2 * (p e * ((r : ℝ) * marginal G p s e / 3) * beta^2)
              = marginal G p s e * ((r : ℝ) * (kappa h beta * beta^2 * p e)) / 6 := by ring
          rw [this]; nlinarith
      _ ≤ _ := by gcongr

end
end StochMatchQuery.Union
end

theorem solution : type_of% @StochMatchQuery.Union.chk_claim_6_2 := @StochMatchQuery.Union.chk_claim_6_2
