-- Prove2me | solution 1 for GlobalTheory.TauPeriod.exists_ball_norm_ex_row_sub_one_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:43.041887+00:00
-- url     : https://prove2.me/submissions/232ba9f9-e61e-4ba8-8628-3d2cdd63eb44

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_46.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOne
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_TauPeriod_per_single_inl
import Theorems.hex_36.hex_3b.Thm_GlobalTheory_TauPeriod_le_norm_ex_sub_one
import Theorems.hex_d1.hex_86.Thm_GlobalTheory_TauPeriod_exists_entry_mulVec_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod
namespace GlobalTheory.TauPeriod
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {g : ℕ} {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap U τ → ∀ b₀ ∈ U, ∃ r > 0, Metric.closedBall b₀ r ⊆ U ∧ ∃ δ > 0,
      ∀ n : Fin g → ℤ, n ≠ 0 → ∃ k : Fin g, ∀ b ∈ Metric.closedBall b₀ r,
        δ ≤ ‖ex n (per (τ b) (Pi.single (Sum.inl k) 1)) - 1‖ := by
  intro E _ _ _ g U τ hτ b₀ hb₀
  obtain ⟨hU, hd, hs⟩ := hτ
  set A : Matrix (Fin g) (Fin g) ℝ := (τ b₀).map Complex.im with hAdef
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 (hs b₀ hb₀).2.det_pos.ne'
  obtain ⟨c, hc, hrow⟩ := exists_entry_mulVec_ge A hAu
  set η : ℝ := c / (2 * ((g : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hev : ∀ᶠ b in nhds b₀, b ∈ U ∧ ∀ k i, |(τ b k i).im - A k i| < η := by
    have hall : ∀ᶠ b in nhds b₀, ∀ k i, |(τ b k i).im - A k i| < η := by
      refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun i => ?_
      have hcont : ContinuousAt (fun b => (τ b k i).im) b₀ :=
        Complex.continuous_im.continuousAt.comp
          ((hd k i).continuousOn.continuousAt (hU.mem_nhds hb₀))
      filter_upwards [hcont.preimage_mem_nhds (Metric.ball_mem_nhds ((τ b₀ k i).im) hη)]
        with b hb
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hb
      simpa [hAdef] using hb
    filter_upwards [hU.mem_nhds hb₀, hall] with b h1 h2 using ⟨h1, h2⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hcb : ∀ b ∈ Metric.closedBall b₀ (ρ / 2),
      b ∈ U ∧ ∀ k i, |(τ b k i).im - A k i| < η := fun b hb =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hb) (by linarith))
  have hpi := Real.pi_pos
  refine ⟨ρ / 2, by positivity, fun b hb => (hcb b hb).1, 1 - Real.exp (-(2 * π * (c / 2))),
    sub_pos.2 ((Real.exp_lt_exp.2 (by nlinarith : -(2 * π * (c / 2)) < 0)).trans_eq Real.exp_zero), fun n hn => ?_⟩
  set v : Fin g → ℝ := fun i => (n i : ℝ) with hvdef
  have hv0 : v ≠ 0 := fun h => hn (funext fun i => by
    have := congrFun h i
    simpa [hvdef] using this)
  have hv1 : 1 ≤ ‖v‖ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
    have h1 : (1 : ℝ) ≤ |v j| := by
      simp only [hvdef]
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hj
    exact h1.trans ((Real.norm_eq_abs (v j)).symm ▸ norm_le_pi_norm v j)
  obtain ⟨k, hk⟩ := hrow v hv0
  refine ⟨k, fun b hb => ?_⟩
  have hbd := (hcb b hb).2 k
  refine le_norm_ex_sub_one n _ (by positivity) ?_
  rw [per_single_inl]
  change c / 2 ≤ |∑ i, v i * (τ b k i).im|
  have hsplit : ∑ i, v i * (τ b k i).im
      = (A *ᵥ v) k + ∑ i, v i * ((τ b k i).im - A k i) := by
    simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun x _ => mul_comm (A k x) (v x)]
    ring
  have herr : |∑ i, v i * ((τ b k i).im - A k i)| ≤ c / 2 * ‖v‖ := by
    calc |∑ i, v i * ((τ b k i).im - A k i)|
        ≤ ∑ i, |v i * ((τ b k i).im - A k i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin g, ‖v‖ * η := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul ((Real.norm_eq_abs (v i)).symm ▸ norm_le_pi_norm v i) (hbd i).le
            (abs_nonneg _) (norm_nonneg _)
      _ = (g : ℝ) * (‖v‖ * η) := by simp
      _ ≤ c / 2 * ‖v‖ := by
          rw [hηdef]
          have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
          have hv := norm_nonneg v
          rw [show (g : ℝ) * (‖v‖ * (c / (2 * ((g : ℝ) + 1))))
              = c / 2 * ‖v‖ * ((g : ℝ) / ((g : ℝ) + 1)) by field_simp]
          have : (g : ℝ) / ((g : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have h0 : 0 ≤ c / 2 * ‖v‖ := by positivity
          nlinarith
  rw [hsplit]
  have h3 : |(A *ᵥ v) k| - |∑ i, v i * ((τ b k i).im - A k i)|
      ≤ |(A *ᵥ v) k + ∑ i, v i * ((τ b k i).im - A k i)| := by
    have := abs_add_le ((A *ᵥ v) k + ∑ i, v i * ((τ b k i).im - A k i))
      (-∑ i, v i * ((τ b k i).im - A k i))
    rw [add_neg_cancel_right, abs_neg] at this
    linarith
  nlinarith
end GlobalTheory.TauPeriod
