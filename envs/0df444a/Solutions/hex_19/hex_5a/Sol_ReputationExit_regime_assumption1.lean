-- Prove2me | solution 1 for ReputationExit.regime_assumption1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:17:33.137782+00:00
-- url     : https://prove2.me/submissions/89fd9f27-9243-4aa4-9ee7-6fd56cabc29e

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_fb.hex_32.Thm_ReputationExit_dominance_regions

set_option autoImplicit false

namespace ReputationExit.T8D

open MeasureTheory Set

lemma surv_pos (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (π : AttackProfile) : 0 < G.survivalProb ς π.1 := by
  have hup := (dominance_regions G hς hA3 π).2.1
  obtain ⟨-, -, -, hppos, -, -, -, -, hpi, -⟩ := hA3
  have h1 : 0 < ∫ θ in Ici 1, G.p θ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun θ => (hppos θ).le)) hpi.integrableOn]
    have : Function.support G.p = univ := by
      ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hppos t).ne'
    rw [this, univ_inter, Real.volume_Ici]; exact ENNReal.zero_lt_top
  refine lt_of_lt_of_le h1 ?_
  unfold RegimeGame.survivalProb
  exact setIntegral_mono_set hpi.integrableOn
    (Filter.Eventually.of_forall (fun θ => (hppos θ).le))
    (Filter.Eventually.of_forall (fun θ hθ => hup θ hθ))

end ReputationExit.T8D

namespace ReputationExit

open MeasureTheory Set

/-- **Assumption 1 holds in the regime game** (p. 21: "Note Assumption 1 is satisfied as well as
`1 - κ(c) < 1 - κ(0)` for all `c > 0`"). For every attack profile and every continuation value
`m`, the action `0` is the unique maximizer over `[0, \bar c]` both of `f(π)[v(c) + m]` and of
`v(c) = 1 - κ(c)`; in particular `1 - κ(c) < 1 - κ(0)` for every `c ∈ (0, \bar c]`. -/
theorem regime_assumption1_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hκ : G.CostStanding) (π : AttackProfile) (m : ℝ) :
    {c ∈ Icc 0 G.cmax | ∀ d ∈ Icc 0 G.cmax,
        G.survivalProb ς π.1 * (1 - G.kappa d + m) ≤ G.survivalProb ς π.1 * (1 - G.kappa c + m)}
      = {0} ∧
    {c ∈ Icc 0 G.cmax | ∀ d ∈ Icc 0 G.cmax, 1 - G.kappa d ≤ 1 - G.kappa c} = {0} ∧
    ∀ c ∈ Icc 0 G.cmax, 0 < c → 1 - G.kappa c < 1 - G.kappa 0 := by
  obtain ⟨-, hmono, hk0, -⟩ := hκ
  have hf := T8D.surv_pos G hς hA3 π
  have h0 : (0 : ℝ) ∈ Icc 0 G.cmax := ⟨le_rfl, G.cmax_pos.le⟩
  have hlt : ∀ c ∈ Icc 0 G.cmax, 0 < c → G.kappa 0 < G.kappa c := fun c hc hc0 =>
    hmono h0 hc hc0
  have hge : ∀ d ∈ Icc 0 G.cmax, G.kappa 0 ≤ G.kappa d := by
    intro d hd
    rcases eq_or_lt_of_le hd.1 with h | h
    · rw [← h]
    · exact (hlt d hd h).le
  have key : ∀ c ∈ Icc 0 G.cmax, G.kappa c ≤ G.kappa 0 → c = 0 := by
    intro c hc hle
    by_contra hne
    have := hlt c hc (lt_of_le_of_ne hc.1 (Ne.symm hne))
    linarith
  refine ⟨?_, ?_, fun c hc hc0 => by linarith [hlt c hc hc0]⟩
  · ext c
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hc, hall⟩
      have := hall 0 h0
      have h2 : 1 - G.kappa 0 + m ≤ 1 - G.kappa c + m := le_of_mul_le_mul_left this hf
      exact key c hc (by linarith)
    · rintro rfl
      refine ⟨h0, fun d hd => ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith [hge d hd]) hf.le
  · ext c
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hc, hall⟩
      have := hall 0 h0
      exact key c hc (by linarith)
    · rintro rfl
      exact ⟨h0, fun d hd => by linarith [hge d hd]⟩

end ReputationExit

open ReputationExit MeasureTheory Set in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hκ : G.CostStanding) (π : AttackProfile) (m : ℝ) :
    {c ∈ Icc 0 G.cmax | ∀ d ∈ Icc 0 G.cmax,
        G.survivalProb ς π.1 * (1 - G.kappa d + m) ≤ G.survivalProb ς π.1 * (1 - G.kappa c + m)}
      = {0} ∧
    {c ∈ Icc 0 G.cmax | ∀ d ∈ Icc 0 G.cmax, 1 - G.kappa d ≤ 1 - G.kappa c} = {0} ∧
    ∀ c ∈ Icc 0 G.cmax, 0 < c → 1 - G.kappa c < 1 - G.kappa 0 :=
  ReputationExit.regime_assumption1_main G hς hA3 hκ π m
