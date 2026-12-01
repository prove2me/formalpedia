-- Prove2me | solution 1 for BOLDSelect.Balance.strictMono_rateD_of_curvature
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:42:01.039816+00:00
-- url     : https://prove2.me/submissions/c38156fc-a8bd-4a06-8d39-5b0863ecf57b

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

lemma cv2_rateI_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) : 0 ≤ rateI Fam x u θ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  refine le_trans ?_ (le_iSup _ (0 : ℝ))
  simp

lemma cv2_le_rateI {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ γ : ℝ) :
    ((γ * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id γ ≤ rateI Fam x u θ :=
  le_iSup (fun l : ℝ => ((l * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id l) γ

lemma cv2_logMGF_ne_bot {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ γ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) :
    BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id γ ≠ ⊥ := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  rw [Ne, ENNReal.log_eq_bot_iff, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  obtain ⟨ω, hω⟩ := h.exists
  simp at hω; exact absurd hω (not_le.2 (Real.exp_pos _))

/-- the finiteness set of `u ↦ I_x(u;θ)` is convex -/
lemma cv2_finite_between {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) {u1 u2 w : ℝ} (h1 : rateI Fam x u1 θ ≠ ⊤)
    (h2 : rateI Fam x u2 θ ≠ ⊤) (hw : w ∈ uIcc u1 u2) : rateI Fam x w θ ≠ ⊤ := by
  have hseg : w ∈ segment ℝ u1 u2 := by rwa [segment_eq_uIcc]
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have h0 : ∀ u, 0 ≤ rateI Fam x u θ := fun u => cv2_rateI_nonneg Fam x u θ hP
  have hc1 : rateI Fam x u1 θ = ((rateI Fam x u1 θ).toReal : EReal) :=
    (EReal.coe_toReal h1 (ne_bot_of_le_ne_bot EReal.zero_ne_bot (h0 u1))).symm
  have hc2 : rateI Fam x u2 θ = ((rateI Fam x u2 θ).toReal : EReal) :=
    (EReal.coe_toReal h2 (ne_bot_of_le_ne_bot EReal.zero_ne_bot (h0 u2))).symm
  set R1 := (rateI Fam x u1 θ).toReal
  set R2 := (rateI Fam x u2 θ).toReal
  have hb1 : ∀ l, ((l * u1 : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id l
      ≤ (R1 : EReal) := fun l => (cv2_le_rateI Fam x u1 θ l).trans hc1.le
  have hb2 : ∀ l, ((l * u2 : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id l
      ≤ (R2 : EReal) := fun l => (cv2_le_rateI Fam x u2 θ l).trans hc2.le
  have hle : rateI Fam x (a • u1 + b • u2) θ ≤ ((a * R1 + b * R2 : ℝ) : EReal) := by
    unfold rateI BellWilliams2001.ThresholdPolicy.legendre
    refine iSup_le fun l => ?_
    have e1 := hb1 l
    have e2 := hb2 l
    have hbot := cv2_logMGF_ne_bot Fam x θ l hP
    generalize BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id l = L at e1 e2 hbot ⊢
    by_cases htop : L = ⊤
    · subst htop; simp
    · rw [← EReal.coe_toReal htop hbot] at e1 e2 ⊢
      rw [← EReal.coe_sub] at e1 e2 ⊢
      rw [EReal.coe_le_coe_iff] at e1 e2 ⊢
      simp only [smul_eq_mul]
      have : l * (a * u1 + b * u2) - L.toReal = a * (l * u1 - L.toReal) + b * (l * u2 - L.toReal) := by
        linear_combination L.toReal * hab
      rw [this]
      exact add_le_add (mul_le_mul_of_nonneg_left e1 ha) (mul_le_mul_of_nonneg_left e2 hb)
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- the `u`-slices of the effective domain are intervals -/
lemma cv2_effDom_between {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) {q u v w : ℝ}
    (hu : (u, q) ∈ effDom Fam x) (hv : (v, q) ∈ effDom Fam x) (hw : w ∈ uIcc u v) :
    (w, q) ∈ effDom Fam x := by
  unfold effDom at hu hv ⊢
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu hv ⊢
  obtain ⟨ε1, hε1, hb1⟩ := hu
  obtain ⟨ε2, hε2, hb2⟩ := hv
  refine ⟨min ε1 ε2, lt_min hε1 hε2, fun p hp => ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
  have hp1 : |p.1 - w| < min ε1 ε2 := lt_of_le_of_lt (le_max_left _ _) hp
  have hp2 : |p.2 - q| < min ε1 ε2 := lt_of_le_of_lt (le_max_right _ _) hp
  set d := p.1 - w
  have m1 : (u + d, p.2) ∈ Metric.ball (u, q) ε1 := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
    exact max_lt (lt_of_lt_of_le hp1 (min_le_left _ _)) (lt_of_lt_of_le hp2 (min_le_left _ _))
  have m2 : (v + d, p.2) ∈ Metric.ball (v, q) ε2 := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
    exact max_lt (lt_of_lt_of_le hp1 (min_le_right _ _)) (lt_of_lt_of_le hp2 (min_le_right _ _))
  have f1 := hb1 m1
  have f2 := hb2 m2
  simp only [mem_ofPred_eq] at f1 f2 ⊢
  have hmem : p.1 ∈ uIcc (u + d) (v + d) := by
    have : p.1 = w + d := by simp [d]
    rw [this]
    rcases le_total u v with h | h
    · rw [uIcc_of_le h] at hw; rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · rw [uIcc_of_ge h] at hw; rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  exact cv2_finite_between Fam x p.2 (hFam x p.2) f1 f2 hmem

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (D2 : ℝ → ℝ → ℝ)
    (hD2 : ∀ θ u, (u, θ) ∈ effDom Fam x →
      HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) :
    ∀ q u v, (u, q) ∈ effDom Fam x → (v, q) ∈ effDom Fam x → u < v →
      rateD Fam x u q < rateD Fam x v q := by
  intro q u v hu hv huv
  have hseg : ∀ w ∈ Icc u v, (w, q) ∈ effDom Fam x := fun w hw =>
    cv2_effDom_between Fam hFam x hu hv (by rw [uIcc_of_le huv.le]; exact hw)
  have hcont : ContinuousOn (fun t => rateD Fam x t q) (Icc u v) := fun w hw =>
    (hD2 q w (hseg w hw)).1.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t => rateD Fam x t q)
    (fun w => D2 w q) huv hcont (fun w hw => (hD2 q w (hseg w (Ioo_subset_Icc_self hw))).1)
  have hpos := (hD2 q ξ (hseg ξ (Ioo_subset_Icc_self hξ))).2
  rw [eq_div_iff (sub_pos.2 huv).ne'] at hξeq
  have : 0 < D2 ξ q * (v - u) := mul_pos hpos (sub_pos.2 huv)
  linarith
