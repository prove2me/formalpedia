-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_affine_measurement_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:18:23.538295+00:00
-- url     : https://prove2.me/submissions/c396ad2a-53b6-4744-af75-be2481516d38

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_83.hex_f3.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_proportional_measurement_error

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (c : J → ℝ) (hc : ∀ j, 0 < c j) (b : J → ℝ) (lo hi : J → ℝ)
    (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j ≤ hi j)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * c j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hobs : ∀ k j, obs k j = c j * Inst.totalExt (Inst.constExt g) j (xs (lam k)) + b j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α j * (obs k j - B j)))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → (B j - b j) / c j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ (B j - b j) / c j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (c j * Inst.totalExt (Inst.constExt g) j xb + b j))) ∧
      (∀ j, lb j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ (B j - b j) / c j + ε ∧ obs k j ≤ B j + ε) ∧
      (∀ j, lo j < lb j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        (B j - b j) / c j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k)) ∧ B j - ε ≤ obs k j) := by
  obtain ⟨lb, xb, hlb, hxb, hge, hle, hlam, hGt, hobsT, hup, hdn⟩ :=
    section_7_price_corridor_separate_steps_proportional_measurement_error N τ hτ μ hμ hsm g
      (fun j => B j - b j) c hc lo hi hlo hlohi α hα hαC xs hxs lam h0 (fun k j => obs k j - b j)
      (fun k j => by rw [hobs k j]; ring)
      (fun k j => by rw [hstep k j]; congr 3; ring)
  refine ⟨lb, xb, hlb, hxb, hge, hle, hlam, hGt, fun j => ?_, fun j hj ε hε => ?_,
    fun j hj ε hε => ?_⟩
  · have := (hobsT j).add_const (b j)
    simpa using this
  · filter_upwards [hup j hj ε hε] with k hk
    exact ⟨hk.1, by linarith [hk.2]⟩
  · filter_upwards [hdn j hj ε hε] with k hk
    exact ⟨hk.1, by linarith [hk.2]⟩
