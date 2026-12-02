-- Prove2me | solution 1 for GMCPBandit.Regret.excess_loss_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:05:33.906663+00:00
-- url     : https://prove2.me/submissions/03473395-e078-4f5a-8846-727e6baf200a

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Theorems.hex_23.hex_7c.Thm_GMCPBandit_Regret_glm_mean_sq_le_kl
import Theorems.hex_94.hex_94.Thm_GMCPBandit_Regret_excess_loss_mean_l2
import Theorems.hex_ce.hex_43.Thm_GMCPBandit_Regret_l2_small_pointwise

open MeasureTheory ProbabilityTheory Metric

namespace GMCPBandit.Regret

private lemma acc_holder (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (B σ : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ B → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (η η' : ℝ) (hη : |η| ≤ B) (hη' : |η'| ≤ B) :
    |meanFn ν g η - meanFn ν g η'| ≤ Real.sqrt (4 * Rmax ^ 2 * (|σ| * |η - η'|)) := by
  have hkl := glm_mean_sq_le_kl ν g Rmax hglm B σ hF η η' hη hη'
  have haeI : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hlip : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      |negLogDens g r η' - negLogDens g r η| ≤ |σ| * |η - η'| := by
    intro r hr
    have hs : Convex ℝ (Set.Icc (-B) B) := convex_Icc _ _
    have h := hs.norm_image_sub_le_of_norm_deriv_le (f := fun η => negLogDens g r η) (C := σ)
      (fun x _ => (hF r hr).1 x) (fun x hx => by
        simpa [Real.norm_eq_abs] using (hF r hr).2 x (abs_le.mpr hx))
      (abs_le.mp hη) (abs_le.mp hη')
    have h' : |negLogDens g r η' - negLogDens g r η| ≤ σ * |η' - η| := by
      simpa [Real.norm_eq_abs] using h
    rw [abs_sub_comm η η']
    exact h'.trans (mul_le_mul_of_nonneg_right (le_abs_self σ) (abs_nonneg _))
  have hg := hglm.integrable η
  have hD : ∫ r, (negLogDens g r η' - negLogDens g r η) * g r η ∂ν ≤ |σ| * |η - η'| := by
    by_cases hint : Integrable (fun r => (negLogDens g r η' - negLogDens g r η) * g r η) ν
    swap
    · rw [integral_undef hint]; positivity
    calc ∫ r, (negLogDens g r η' - negLogDens g r η) * g r η ∂ν
        ≤ ∫ r, |σ| * |η - η'| * g r η ∂ν := by
          refine integral_mono_ae hint (hg.const_mul _) ?_
          · filter_upwards [haeI] with r hr
            have := hglm.pos r hr η
            calc (negLogDens g r η' - negLogDens g r η) * g r η
                ≤ |negLogDens g r η' - negLogDens g r η| * g r η :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) this.le
              _ ≤ |σ| * |η - η'| * g r η := mul_le_mul_of_nonneg_right (hlip r hr) this.le
      _ = |σ| * |η - η'| := by rw [integral_const_mul, hglm.normalized η, mul_one]
  apply Real.abs_le_sqrt
  calc (meanFn ν g η - meanFn ν g η') ^ 2
      ≤ 4 * Rmax ^ 2 * ∫ r, (negLogDens g r η' - negLogDens g r η) * g r η ∂ν := hkl
    _ ≤ 4 * Rmax ^ 2 * (|σ| * |η - η'|) :=
        mul_le_mul_of_nonneg_left hD (by positivity)

private lemma acc_dot_le {d : ℕ} (x ξ : Fin d → ℝ) (c : ℝ) (hx : ∀ i, |x i| ≤ c) :
    |x ⬝ᵥ ξ| ≤ c * l1 ξ := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)

private lemma acc_clamp_lip (xmax a b : ℝ) :
    |max (-xmax) (min xmax a) - max (-xmax) (min xmax b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX]
    (𝒳 : Set (Fin d → ℝ)) (hPX : PX 𝒳ᶜ = 0) (xmax b : ℝ) (hxmax : 0 ≤ xmax) (hb : 0 ≤ b)
    (h𝒳 : ∀ x ∈ 𝒳, ∀ j, |x j| ≤ xmax) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (σ : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β0 β' : Fin d → ℝ, l1 β0 ≤ b → l1 β' ≤ b →
      ∫ x, (∫ r, (negLogDens g r (x ⬝ᵥ β') - negLogDens g r (x ⬝ᵥ β0)) *
        g r (x ⬝ᵥ β0) ∂ν) ∂PX < ε →
      PX {x | δ < |meanFn ν g (x ⬝ᵥ β') - meanFn ν g (x ⬝ᵥ β0)|} = 0 := by
  have hR := hglm.Rmax_pos
  set r : ℝ := δ ^ 2 / (64 * Rmax ^ 2 * (|σ| * b + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hsupp : PX {x | ¬ ∀ i, |x i| ≤ xmax} = 0 :=
    measure_mono_null (fun x hx hx𝒳 => hx (h𝒳 x hx𝒳)) hPX
  obtain ⟨p, hp, hpt⟩ := l2_small_pointwise PX xmax r hr0 hsupp
  refine ⟨(δ / 2) ^ 2 * p / (4 * Rmax ^ 2), by positivity, ?_⟩
  intro β0 β' h0 h' hexc
  set c : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => max (-xmax) (min xmax (x i)) with hc
  have hcb : ∀ x i, |c x i| ≤ xmax := fun x i =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcid : ∀ x ∈ 𝒳, c x = x := by
    intro x hx; funext i
    have := abs_le.mp (h𝒳 x hx i)
    simp only [hc]
    rw [min_eq_right this.2, max_eq_right this.1]
  have hB : ∀ x, ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → |c x ⬝ᵥ ξ| ≤ b * xmax := fun x ξ hξ =>
    (acc_dot_le (c x) ξ xmax (hcb x)).trans (by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left hξ hxmax)
  have hosc1 : ∀ x y, dist x y < r → ∀ ξ : Fin d → ℝ, l1 ξ ≤ b →
      |meanFn ν g (c x ⬝ᵥ ξ) - meanFn ν g (c y ⬝ᵥ ξ)| ≤ δ / 4 := by
    intro x y hxy ξ hξ
    refine (acc_holder ν g Rmax hglm (b * xmax) σ hF _ _ (hB x ξ hξ) (hB y ξ hξ)).trans ?_
    have hdiff : |c x ⬝ᵥ ξ - c y ⬝ᵥ ξ| ≤ dist x y * l1 ξ := by
      rw [← sub_dotProduct]
      refine acc_dot_le _ ξ _ (fun i => ?_)
      simp only [Pi.sub_apply, hc]
      refine (acc_clamp_lip xmax (x i) (y i)).trans ?_
      have := dist_le_pi_dist x y i
      rwa [Real.dist_eq] at this
    have hle : 4 * Rmax ^ 2 * (|σ| * |c x ⬝ᵥ ξ - c y ⬝ᵥ ξ|) ≤ (δ / 4) ^ 2 := by
      have h1 : |c x ⬝ᵥ ξ - c y ⬝ᵥ ξ| ≤ r * b :=
        hdiff.trans (mul_le_mul hxy.le hξ (by unfold l1; positivity) hr0.le)
      have h2 : |σ| * |c x ⬝ᵥ ξ - c y ⬝ᵥ ξ| ≤ (|σ| * b + 1) * r := by
        calc |σ| * |c x ⬝ᵥ ξ - c y ⬝ᵥ ξ| ≤ |σ| * (r * b) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ ≤ (|σ| * b + 1) * r := by nlinarith [abs_nonneg σ]
      have h3 : (|σ| * b + 1) * r = δ ^ 2 / (64 * Rmax ^ 2) := by
        rw [hr]; field_simp
      calc 4 * Rmax ^ 2 * (|σ| * |c x ⬝ᵥ ξ - c y ⬝ᵥ ξ|)
          ≤ 4 * Rmax ^ 2 * (δ ^ 2 / (64 * Rmax ^ 2)) :=
            mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
        _ = (δ / 4) ^ 2 := by field_simp; ring
    calc Real.sqrt (4 * Rmax ^ 2 * (|σ| * |c x ⬝ᵥ ξ - c y ⬝ᵥ ξ|)) ≤ Real.sqrt ((δ / 4) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = δ / 4 := Real.sqrt_sq (by positivity)
  set φ : (Fin d → ℝ) → ℝ := fun x => meanFn ν g (c x ⬝ᵥ β') - meanFn ν g (c x ⬝ᵥ β0) with hφ
  have hosc : ∀ x y, dist x y < r → |φ x - φ y| ≤ δ / 2 := by
    intro x y hxy
    have e1 := hosc1 x y hxy β' h'
    have e2 := hosc1 x y hxy β0 h0
    have : φ x - φ y = (meanFn ν g (c x ⬝ᵥ β') - meanFn ν g (c y ⬝ᵥ β')) -
        (meanFn ν g (c x ⬝ᵥ β0) - meanFn ν g (c y ⬝ᵥ β0)) := by simp only [hφ]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  have hae𝒳 : ∀ᵐ x ∂PX, x ∈ 𝒳 := mem_ae_iff.mpr hPX
  have hF' : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ := hF
  have hl2 := excess_loss_mean_l2 PX 𝒳 hPX ν g Rmax hglm (b * xmax) σ hF' β0 β'
    (fun x hx => ⟨by have := hB x β0 h0; rwa [hcid x hx] at this,
      by have := hB x β' h'; rwa [hcid x hx] at this⟩)
  have hint : ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂PX < ENNReal.ofReal ((δ / 2) ^ 2 * p) := by
    have hcongr : ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂PX =
        ∫⁻ x, ENNReal.ofReal ((meanFn ν g (x ⬝ᵥ β') - meanFn ν g (x ⬝ᵥ β0)) ^ 2) ∂PX := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae𝒳] with x hx
      simp only [hφ, hcid x hx]
    rw [hcongr]
    refine lt_of_le_of_lt hl2 ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have h4 : 0 < 4 * Rmax ^ 2 := by positivity
    calc 4 * Rmax ^ 2 * _ < 4 * Rmax ^ 2 * ((δ / 2) ^ 2 * p / (4 * Rmax ^ 2)) :=
          mul_lt_mul_of_pos_left hexc h4
      _ = (δ / 2) ^ 2 * p := by field_simp
  have hnull := hpt φ δ hδ hosc hint
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hnull hPX)
  by_cases hx𝒳 : x ∈ 𝒳
  · left
    show δ < |φ x|
    simp only [hφ, hcid x hx𝒳]; exact hx
  · right; exact hx𝒳

