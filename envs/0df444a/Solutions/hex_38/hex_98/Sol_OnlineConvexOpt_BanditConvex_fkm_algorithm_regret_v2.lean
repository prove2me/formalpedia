-- Prove2me | solution 1 for OnlineConvexOpt.BanditConvex.fkm_algorithm_regret_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:30:39.599934+00:00
-- url     : https://prove2.me/submissions/09e23ed8-dab4-47d7-93d6-12bdecbeb1ca

import Mathlib
import Definitions.hex_b2.hex_af.Def_OnlineConvexOpt_BanditConvex_SmoothedFunction
import Definitions.hex_80.hex_15.Def_OnlineConvexOpt_BanditConvex_UniformOnUnitSphere_v2
import Definitions.hex_2f.hex_11.Def_OnlineConvexOpt_FirstOrder_Protocol_v2

open MeasureTheory

namespace FKM

open scoped RealInnerProductSpace
open Complex

lemma sphere_inv_integral {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ.map L = μ)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    ∫ x, f (L x) ∂μ = ∫ x, f x ∂μ := by
  conv_rhs => rw [← hμ L]
  exact (integral_map_equiv L.toHomeomorph.toMeasurableEquiv f).symm

lemma sphere_charFun_norm {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ.map L = μ)
    (a e : EuclideanSpace ℝ (Fin n)) (h : ‖a‖ = ‖e‖) :
    charFun μ a = charFun μ e := by
  set R := Submodule.reflection (ℝ ∙ (a - e))ᗮ with hR
  have hRa : R a = e := Submodule.reflection_sub h
  have key : ∀ x, ⟪R x, e⟫ = ⟪x, a⟫ := by
    intro x
    rw [← hRa, LinearIsometryEquiv.inner_map_map]
  rw [charFun_apply, charFun_apply]
  rw [← sphere_inv_integral μ hμ R (fun x => cexp (⟪x, e⟫ * I))]
  simp only [key]

/-- Two rotation-invariant probability measures on the unit sphere of `ℝⁿ` coincide. -/
theorem sphere_law_unique {n : ℕ} (hn : 0 < n) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h1 : ∀ᵐ x ∂μ₁, ‖x‖ = 1) (h2 : ∀ᵐ x ∂μ₂, ‖x‖ = 1)
    (i1 : ∀ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ₁.map L = μ₁)
    (i2 : ∀ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ₂.map L = μ₂) :
    μ₁ = μ₂ := by
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 _
  have hnorm : ∀ (r : ℝ) (y : EuclideanSpace ℝ (Fin n)), ‖y‖ = 1 → ‖r • y‖ = ‖r • e₀‖ := by
    intro r y hy
    rw [norm_smul, norm_smul, hy, he₀]
  have main : ∀ r : ℝ, charFun μ₁ (r • e₀) = charFun μ₂ (r • e₀) := by
    intro r
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
      fun x y => cexp (⟪x, r • y⟫ * I)
    have hint : Integrable (Function.uncurry f) (μ₁.prod μ₂) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
      · apply Continuous.aestronglyMeasurable
        unfold f
        fun_prop
      · simp only [Function.uncurry, f]
        rw [Complex.norm_exp_ofReal_mul_I]
    have hswap := integral_integral_swap hint
    have hA : (∫ y, ∫ x, f x y ∂μ₁ ∂μ₂) = charFun μ₁ (r • e₀) := by
      have : (fun y => ∫ x, f x y ∂μ₁) =ᵐ[μ₂] fun _ => charFun μ₁ (r • e₀) := by
        filter_upwards [h2] with y hy
        exact sphere_charFun_norm μ₁ i1 _ _ (hnorm r y hy)
      rw [integral_congr_ae this]
      simp
    have hB : (∫ x, ∫ y, f x y ∂μ₂ ∂μ₁) = charFun μ₂ (r • e₀) := by
      have : (fun x => ∫ y, f x y ∂μ₂) =ᵐ[μ₁] fun _ => charFun μ₂ (r • e₀) := by
        filter_upwards [h1] with x hx
        rw [← sphere_charFun_norm μ₂ i2 _ _ (hnorm r x hx), charFun_apply]
        congr 1
        funext y
        simp only [f, inner_smul_right, real_inner_comm]
      rw [integral_congr_ae this]
      simp
    rw [← hA, ← hB, hswap]
  apply Measure.ext_of_charFun
  funext ξ
  have hξ : ‖ξ‖ = ‖‖ξ‖ • e₀‖ := by
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_norm]
  rw [sphere_charFun_norm μ₁ i1 _ _ hξ, sphere_charFun_norm μ₂ i2 _ _ hξ, main]

end FKM

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace FKM

variable {n : ℕ}

local notation "Eu" n => EuclideanSpace ℝ (Fin n)

theorem finrank_eu (n : ℕ) : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

/-- Polar coordinates for an integrable function on `ℝⁿ`. -/
theorem polar_integral (hn : 0 < n) (H : (EuclideanSpace ℝ (Fin n)) → ℝ) (hH : Integrable H) :
    ∫ x, H x = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * H (r • (u : EuclideanSpace ℝ (Fin n))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
    exact Module.nontrivial_of_finrank_pos this
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  set g : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ)) → ℝ :=
    fun p => H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n)))
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have key : ∀ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _),
      g (homeomorphUnitSphereProd _ x) = H x := by
    intro x
    have hx : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := x.2
    simp only [g, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  have h1 : ∫ x, H x ∂μ = ∫ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), H x ∂(μ.comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 : ∫ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), H x ∂(μ.comap (↑)) =
      ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) g]
    simp only [key]
  have hgint : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have : (g ∘ homeomorphUnitSphereProd _) = fun x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) => H x := funext key
    rw [this]
    exact (integrableOn_iff_comap_subtypeVal (f := H) (measurableSet_singleton _).compl).1
      hH.integrableOn
  rw [h1, h2, integral_prod _ hgint]
  congr 1
  funext u
  simp only [g, Measure.volumeIoiPow, ENNReal.ofReal, finrank_eu]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ ↦ Real.toNNReal (a ^ (n - 1)) • H (a • (u : EuclideanSpace ℝ (Fin n))))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Radial function of the shifted unit ball `closedBall (t • w) 1` in the direction `u`. -/
noncomputable def rho {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  t * ⟪u, w⟫ + Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))

theorem inner_sq_le {u w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) : ⟪u, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h := abs_real_inner_le_norm u w
  rw [hu, one_mul] at h
  have := sq_abs ⟪u, w⟫
  nlinarith [abs_nonneg ⟪u, w⟫, norm_nonneg w]

theorem rho_facts {u w : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : ‖u‖ = 1) (ht : |t| * ‖w‖ < 1) :
    let s := Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))
    0 < s ∧ s ^ 2 = 1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) ∧ |t * ⟪u, w⟫| < s := by
  intro s
  have hc := inner_sq_le (w := w) hu
  have ht2 : t ^ 2 * ‖w‖ ^ 2 < 1 := by
    have h0 : 0 ≤ |t| * ‖w‖ := mul_nonneg (abs_nonneg t) (norm_nonneg w)
    have : (|t| * ‖w‖) ^ 2 < 1 := by nlinarith
    rwa [mul_pow, sq_abs] at this
  have hq : 0 < 1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) := by nlinarith [sq_nonneg t, sq_nonneg ⟪u, w⟫]
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hs2 : s ^ 2 = 1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) := Real.sq_sqrt hq.le
  refine ⟨hs, hs2, ?_⟩
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (t * ⟪u, w⟫ + s), sq_nonneg (t * ⟪u, w⟫ - s)]

theorem rho_pos {u w : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : ‖u‖ = 1) (ht : |t| * ‖w‖ < 1) :
    0 < rho w t u := by
  obtain ⟨_, _, h3⟩ := rho_facts hu ht
  unfold rho
  have := neg_abs_le (t * ⟪u, w⟫)
  linarith

theorem mem_shift_iff {u w : EuclideanSpace ℝ (Fin n)} {t r : ℝ} (hu : ‖u‖ = 1)
    (ht : |t| * ‖w‖ < 1) (hr : 0 < r) :
    ‖r • u - t • w‖ ≤ 1 ↔ r ≤ rho w t u := by
  obtain ⟨hs, hs2, h3⟩ := rho_facts hu ht
  set s := Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))
  have hn2 : ‖r • u - t • w‖ ^ 2 = r ^ 2 - 2 * r * t * ⟪u, w⟫ + t ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hu,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_pow, sq_abs]
    simp only [RCLike.conj_to_real]
    ring
  have hab := abs_lt.1 h3
  unfold rho
  constructor
  · intro h
    have h' : ‖r • u - t • w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (r • u - t • w)]
    rw [hn2] at h'
    nlinarith
  · intro h
    have h' : ‖r • u - t • w‖ ^ 2 ≤ 1 := by
      rw [hn2]; nlinarith
    nlinarith [norm_nonneg (r • u - t • w)]

theorem ball_integral_shift (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (x w : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : |t| * ‖w‖ < 1) :
    ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + t • w + v) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in (0 : ℝ)..(rho w t u), r ^ (n - 1) * f (x + r • (u : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun v => f (x + t • w + v))
  have hGint : Integrable G := by
    refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
    exact (hf.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [← integral_indicator measurableSet_closedBall]
  change ∫ v, G v = _
  rw [← integral_sub_right_eq_self G (t • w)]
  rw [polar_integral hn (fun y => G (y - t • w)) (hGint.comp_sub_right _)]
  congr 1
  funext u
  have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hρ := rho_pos hu ht
  rw [intervalIntegral.integral_of_le hρ.le, ← Ioi_inter_Iic,
    ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : (0 : ℝ) < r := hr
  simp only [G, Set.indicator, mem_closedBall, dist_zero_right, mem_Iic]
  by_cases h : r ≤ rho w t u
  · rw [if_pos ((mem_shift_iff hu ht hr').2 h), if_pos h]
    congr 2; abel
  · rw [if_neg (fun h' => h ((mem_shift_iff hu ht hr').1 h')), if_neg h, mul_zero]

theorem rho_hasDerivAt {u w : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : ‖u‖ = 1)
    (ht : |t| * ‖w‖ < 1) :
    HasDerivAt (fun t => rho w t u)
      (⟪u, w⟫ + (-(2 * t * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))) /
        (2 * Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)))) t := by
  obtain ⟨hs, -, -⟩ := rho_facts hu ht
  have h1 : HasDerivAt (fun t : ℝ => t * ⟪u, w⟫) ⟪u, w⟫ t := by
    simpa using (hasDerivAt_id t).mul_const ⟪u, w⟫
  have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))
      (-(2 * t * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))) t := by
    have := ((hasDerivAt_pow 2 t).mul_const (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)).const_sub 1
    exact this.congr_deriv (by norm_num)
  have hne : (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)) ≠ 0 := by
    intro h0; rw [h0, Real.sqrt_zero] at hs; exact lt_irrefl _ hs
  exact h1.add (h2.sqrt hne)

theorem ball_hasDerivAt_aux (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (x w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in (0 : ℝ)..(rho w t u), r ^ (n - 1) * f (x + r • (u : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + (u : EuclideanSpace ℝ (Fin n))) *
          ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) 0 := by
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set k : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℝ := fun u r => r ^ (n - 1) * f (x + r • (u : EuclideanSpace ℝ (Fin n)))
  have hk : Continuous (Function.uncurry k) := by
    unfold k; fun_prop
  set F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun t u => ∫ r in (0 : ℝ)..(rho w t u), k u r
  set ρ' : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun t u => ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ +
    (-(2 * t * (‖w‖ ^ 2 - ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ ^ 2))) /
      (2 * Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ ^ 2)))
  set F' : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun t u => k u (rho w t u) * ρ' t u
  have hρc : ∀ t, Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => rho w t u := by
    intro t; unfold rho; fun_prop
  have hFc : ∀ t, Continuous (F t) := fun t =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hk (hρc t)
  have hF'0 : F' 0 = fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => f (x + (u : EuclideanSpace ℝ (Fin n))) *
      ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ := by
    funext u
    simp [F', ρ', k, rho]
  -- uniform bounds
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 2).exists_bound_of_continuousOn hf.continuousOn
  set ε : ℝ := 1 / (2 * (‖w‖ + 1))
  have hε : 0 < ε := by positivity
  have hεw : ε * ‖w‖ < 1 / 2 := by
    have : ε * ‖w‖ = ‖w‖ / (2 * (‖w‖ + 1)) := by ring
    rw [this, div_lt_iff₀ (by positivity)]; linarith [norm_nonneg w]
  have hball : ∀ t ∈ ball (0 : ℝ) ε, |t| * ‖w‖ < 1 / 2 := by
    intro t ht
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    calc |t| * ‖w‖ ≤ ε * ‖w‖ := by gcongr
      _ < 1 / 2 := hεw
  have hbound : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ ball (0 : ℝ) ε, ‖F' t u‖ ≤ 2 ^ (n - 1) * M * (2 * ‖w‖) := by
    intro u t ht
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have ht' := hball t ht
    obtain ⟨hs, hs2, h3⟩ := rho_facts hu (by linarith : |t| * ‖w‖ < 1)
    set a := ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫
    set s := Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - a ^ 2))
    have hc := inner_sq_le (w := w) hu
    have ha : |a| ≤ ‖w‖ := by
      have h := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin n)) w
      rwa [hu, one_mul] at h
    have hta : |t * a| ≤ |t| * ‖w‖ := by rw [abs_mul]; gcongr
    have ht2 : t ^ 2 * ‖w‖ ^ 2 ≤ 1 / 4 := by
      have h0 : 0 ≤ |t| * ‖w‖ := mul_nonneg (abs_nonneg t) (norm_nonneg w)
      have : (|t| * ‖w‖) ^ 2 ≤ 1 / 4 := by nlinarith
      rwa [mul_pow, sq_abs] at this
    have hs_ge : 1 / 2 ≤ s := by nlinarith [sq_nonneg t, sq_nonneg a]
    have hs_le : s ≤ 1 := by nlinarith [sq_nonneg t, sq_nonneg (‖w‖ ^ 2 - a ^ 2)]
    have hρ0 : 0 ≤ rho w t u := (rho_pos hu (by linarith)).le
    have hρ2 : rho w t u ≤ 2 := by
      unfold rho; have := le_abs_self (t * a); linarith
    have hfρ : ‖f (x + rho w t u • (u : EuclideanSpace ℝ (Fin n)))‖ ≤ M := by
      apply hM
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hρ0]
      exact hρ2
    have hpow : ‖rho w t u ^ (n - 1)‖ ≤ 2 ^ (n - 1) := by
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hρ0]
      exact pow_le_pow_left₀ hρ0 hρ2 _
    have hρ' : ‖ρ' t u‖ ≤ 2 * ‖w‖ := by
      simp only [ρ', Real.norm_eq_abs]
      change |a + -(2 * t * (‖w‖ ^ 2 - a ^ 2)) / (2 * s)| ≤ 2 * ‖w‖
      have hq : |(-(2 * t * (‖w‖ ^ 2 - a ^ 2))) / (2 * s)| ≤ ‖w‖ := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * s), div_le_iff₀ (by positivity)]
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ ‖w‖ ^ 2 - a ^ 2),
          abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have h0 : 0 ≤ |t| * ‖w‖ := mul_nonneg (abs_nonneg t) (norm_nonneg w)
        nlinarith [norm_nonneg w, abs_nonneg t, sq_nonneg a]
      calc |a + -(2 * t * (‖w‖ ^ 2 - a ^ 2)) / (2 * s)|
          ≤ |a| + |(-(2 * t * (‖w‖ ^ 2 - a ^ 2))) / (2 * s)| := abs_add_le _ _
        _ ≤ ‖w‖ + ‖w‖ := add_le_add ha hq
        _ = 2 * ‖w‖ := by ring
    simp only [F', k, norm_mul]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hfρ
    exact mul_le_mul (mul_le_mul hpow hfρ (norm_nonneg _) (by positivity)) hρ' (norm_nonneg _)
      (by positivity)
  have hint0 : Integrable (F 0) σ :=
    (hFc 0).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hdiff : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ ball (0 : ℝ) ε,
      HasDerivAt (F · u) (F' t u) t := by
    intro u t ht
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have hG : HasDerivAt (fun b => ∫ r in (0 : ℝ)..b, k u r) (k u (rho w t u)) (rho w t u) :=
      ((hk.uncurry_left u).integral_hasStrictDerivAt 0 _).hasDerivAt
    exact hG.comp t (rho_hasDerivAt hu (lt_trans (hball t ht) (by norm_num)))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (F := F) (F' := F')
    (x₀ := 0) (bound := fun _ => 2 ^ (n - 1) * M * (2 * ‖w‖)) (ball_mem_nhds 0 hε)
    (Filter.Eventually.of_forall fun t => (hFc t).aestronglyMeasurable) hint0
    (by rw [hF'0]; fun_prop) (ae_of_all _ fun u t ht => hbound u t ht) (integrable_const _)
    (ae_of_all _ fun u t ht => hdiff u t ht)
  rw [hF'0] at hmain
  exact hmain.2

theorem ball_hasDerivAt (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (x w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + t • w + v))
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + (u : EuclideanSpace ℝ (Fin n))) *
          ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) 0 := by
  refine (ball_hasDerivAt_aux hn f hf x w).congr_of_eventuallyEq ?_
  have hε : (0 : ℝ) < 1 / (‖w‖ + 1) := by positivity
  filter_upwards [ball_mem_nhds (0 : ℝ) hε] with t ht
  apply ball_integral_shift hn f hf x w t
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  calc |t| * ‖w‖ ≤ 1 / (‖w‖ + 1) * ‖w‖ := by gcongr
    _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith

/-- The normalized uniform (surface) measure on the unit sphere of `ℝⁿ`, realized as the
radial projection of the normalized volume of the unit ball. -/
noncomputable def sphereMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ •
    (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).map
      (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖⁻¹ • v)

theorem eu_nontrivial (hn : 0 < n) : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  exact Module.nontrivial_of_finrank_pos this

theorem measurable_radial :
    Measurable (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖⁻¹ • v) := by fun_prop

theorem vol_ball_pos (hn : 0 < n) : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have := eu_nontrivial hn
  exact measure_ball_pos _ _ one_pos

theorem sphereMeasure_isProb (hn : 0 < n) : IsProbabilityMeasure (sphereMeasure n) := by
  constructor
  rw [sphereMeasure, Measure.smul_apply, Measure.map_apply measurable_radial MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (vol_ball_pos hn).ne' measure_ball_lt_top.ne

theorem sphereMeasure_ae (hn : 0 < n) : ∀ᵐ y ∂(sphereMeasure n), ‖y‖ = 1 := by
  have := eu_nontrivial hn
  rw [sphereMeasure]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff measurable_radial.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  have h0 : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), v ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae h0] with v hv
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem sphereMeasure_inv (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (sphereMeasure n).map L = sphereMeasure n := by
  rw [sphereMeasure, Measure.map_smul, Measure.map_map L.continuous.measurable measurable_radial]
  have hcomm : (L ∘ fun v : EuclideanSpace ℝ (Fin n) => ‖v‖⁻¹ • v) =
      (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖⁻¹ • v) ∘ L := by
    funext v; simp
  rw [hcomm, ← Measure.map_map measurable_radial L.continuous.measurable]
  have hpre : L ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ball 0 1 := by
    ext v; simp
  have := (L.measurePreserving.restrict_preimage (s := ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    measurableSet_ball)
  rw [hpre] at this
  rw [this.map_eq]

theorem integral_sphereMeasure (hn : 0 < n) (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : Continuous h) :
    ∫ y, h y ∂(sphereMeasure n) =
      ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹ * (1 / n) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h u
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [sphereMeasure, integral_smul_measure,
    integral_map measurable_radial.aemeasurable hh.aestronglyMeasurable, ENNReal.toReal_inv,
    smul_eq_mul, mul_assoc]
  congr 1
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
    hh.continuousOn
  have hNle : ∀ v : EuclideanSpace ℝ (Fin n), ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    intro v
    rw [norm_smul, norm_inv, norm_norm]
    by_cases hv : v = 0
    · simp [hv]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hint : IntegrableOn (fun v : EuclideanSpace ℝ (Fin n) => h (‖v‖⁻¹ • v))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hh.measurable.comp measurable_radial).aestronglyMeasurable C (ae_of_all _ fun v => ?_)
    exact hC _ (by rw [mem_closedBall, dist_zero_right]; exact hNle v)
  rw [← integral_indicator measurableSet_ball,
    polar_integral hn _ ((integrable_indicator_iff measurableSet_ball).2 hint),
    ← integral_const_mul]
  congr 1
  funext u
  have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have h1 : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) * (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
      (fun v => h (‖v‖⁻¹ • v)) (r • (u : EuclideanSpace ℝ (Fin n))) =
      (Iio (1 : ℝ)).indicator (fun r => r ^ (n - 1) * h u) r := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr']
    simp only [Set.indicator, mem_ball, dist_zero_right, hnorm, mem_Iio]
    split_ifs with h1
    · rw [smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]
    · rw [mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [this]
  simp

theorem smoothed_hasDerivAt (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (δ : ℝ) (hδ : 0 < δ) (x w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => OnlineConvexOpt.BanditConvex.SmoothedFunction f δ (x + t • w))
      ((n / δ) * ∫ y, f (x + δ • y) * ⟪y, w⟫ ∂(sphereMeasure n)) 0 := by
  have := eu_nontrivial hn
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => f (δ • y)
  have hg : Continuous g := hf.comp (continuous_const_smul δ)
  have hb := ball_hasDerivAt hn g hg (δ⁻¹ • x) w
  have hc : HasDerivAt (fun t : ℝ => t / δ) (1 / δ) 0 := (hasDerivAt_id (0 : ℝ)).div_const δ
  have hcomp := (HasDerivAt.comp_of_eq (0 : ℝ) hb hc (by simp)).const_mul
    ((volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹
  have hfun : (fun t : ℝ => OnlineConvexOpt.BanditConvex.SmoothedFunction f δ (x + t • w)) =
      fun t => ((volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹ *
        ((fun s : ℝ => ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          g (δ⁻¹ • x + s • w + v)) ∘ fun t : ℝ => t / δ) t := by
    funext t
    simp only [OnlineConvexOpt.BanditConvex.SmoothedFunction, Function.comp, g]
    congr 1
    refine setIntegral_congr_fun measurableSet_closedBall fun v _ => ?_
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul,
      mul_div_cancel₀ _ hδ.ne']
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [integral_sphereMeasure hn _ (by fun_prop), Measure.addHaar_closedBall_eq_addHaar_ball]
  have hD : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g (δ⁻¹ • x + (u : EuclideanSpace ℝ (Fin n))) *
        ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + δ • (u : EuclideanSpace ℝ (Fin n))) *
        ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    congr 1; funext u
    simp only [g, smul_add, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  rw [hD]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end FKM

open MeasureTheory ProbabilityTheory

namespace FKM

/-- A process driven by the innovations `u t` through `x (t+1) = Ψ t (x t) (u t)`. -/
def recProc {Ω E : Type*} (x0 : E) (Ψ : ℕ → E → E → E) (u : ℕ → Ω → E) : ℕ → Ω → E
  | 0 => fun _ => x0
  | t + 1 => fun ω => Ψ t (recProc x0 Ψ u t ω) (u t ω)

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem recProc_measurable (x0 : EuclideanSpace ℝ (Fin n))
    (Ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΨ : ∀ t, Measurable (Function.uncurry (Ψ t)))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hu : ∀ t, Measurable (u t)) (t : ℕ) :
    Measurable (recProc x0 Ψ u t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact (hΨ t).comp (ih.prodMk (hu t))

omit [MeasurableSpace Ω] in
theorem recProc_measurable_past (x0 : EuclideanSpace ℝ (Fin n))
    (Ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΨ : ∀ t, Measurable (Function.uncurry (Ψ t)))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Measurable[⨆ i ∈ {i | i < t}, MeasurableSpace.comap (u i) inferInstance]
      (recProc x0 Ψ u t) := by
  induction t with
  | zero => exact @measurable_const _ _ _ (_) _
  | succ t ih =>
    have hmono : (⨆ i ∈ {i | i < t}, MeasurableSpace.comap (u i) inferInstance)
        ≤ (⨆ i ∈ {i | i < t + 1}, MeasurableSpace.comap (u i) inferInstance) := by
      refine iSup₂_le fun i hi => ?_
      exact le_iSup₂ (f := fun i (_ : i ∈ {i | i < t + 1}) =>
        MeasurableSpace.comap (u i) inferInstance) i (by simp at hi ⊢; omega)
    have h1 : Measurable[⨆ i ∈ {i | i < t + 1}, MeasurableSpace.comap (u i) inferInstance]
        (recProc x0 Ψ u t) := ih.mono hmono le_rfl
    have h2 : Measurable[⨆ i ∈ {i | i < t + 1}, MeasurableSpace.comap (u i) inferInstance]
        (u t) := by
      rw [measurable_iff_comap_le]
      exact le_iSup₂ (f := fun i (_ : i ∈ {i | i < t + 1}) =>
        MeasurableSpace.comap (u i) inferInstance) t (by simp)
    exact (hΨ t).comp (h1.prodMk h2)

theorem recProc_indepFun {P : Measure Ω} [IsProbabilityMeasure P] (x0 : EuclideanSpace ℝ (Fin n))
    (Ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΨ : ∀ t, Measurable (Function.uncurry (Ψ t)))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hu : ∀ t, Measurable (u t))
    (hind : iIndepFun u P) (t : ℕ) :
    IndepFun (recProc x0 Ψ u t) (u t) P := by
  have hI : iIndep (fun i => MeasurableSpace.comap (u i) inferInstance) P :=
    (iIndepFun_iff_iIndep _ u P).1 hind
  have hdisj : Disjoint {i | i < t} ({t} : Set ℕ) := by
    rw [Set.disjoint_singleton_right]; simp
  have h := indep_iSup_of_disjoint (fun i => (hu i).comap_le) hI hdisj
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le h ?_ ?_
  · exact (measurable_iff_comap_le).1 (recProc_measurable_past x0 Ψ hΨ u t)
  · exact le_iSup₂ (f := fun i (_ : i ∈ ({t} : Set ℕ)) =>
        MeasurableSpace.comap (u i) inferInstance) t rfl

/-- Integrating a function of two independent random variables: freeze the first. -/
theorem integral_indepFun_comp {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hh : StronglyMeasurable (Function.uncurry h))
    (hint : Integrable (fun ω => h (X ω) (Y ω)) P) :
    ∫ ω, h (X ω) (Y ω) ∂P = ∫ ω, (∫ v, h (X ω) v ∂(P.map Y)) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY
  have hXYm : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  have e1 : ∫ ω, h (X ω) (Y ω) ∂P
      = ∫ p, Function.uncurry h p ∂(P.map (fun ω => (X ω, Y ω))) := by
    rw [integral_map hXYm.aemeasurable hh.aestronglyMeasurable]
    rfl
  have hint' : Integrable (Function.uncurry h) (P.map (fun ω => (X ω, Y ω))) := by
    rw [integrable_map_measure hh.aestronglyMeasurable hXYm.aemeasurable]
    exact hint
  rw [hmap] at e1 hint'
  rw [e1, integral_prod _ hint']
  have hsm : StronglyMeasurable (fun x => ∫ v, h x v ∂(P.map Y)) :=
    hh.integral_prod_right'
  exact integral_map hX.aemeasurable hsm.aestronglyMeasurable

end FKM


open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace FKM
open OnlineConvexOpt.BanditConvex

theorem law_eq_sphereMeasure {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    (U : Ω → EuclideanSpace ℝ (Fin n)) (hU : IsUniformOnUnitSphere Prob U) :
    Prob.map U = sphereMeasure n := by
  have := sphereMeasure_isProb hn
  have : IsProbabilityMeasure (Prob.map U) := Measure.isProbabilityMeasure_map hU.1.aemeasurable
  refine sphere_law_unique hn _ _ ?_ (sphereMeasure_ae hn) ?_ sphereMeasure_inv
  · rw [ae_map_iff hU.1.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    filter_upwards [hU.2.1] with ω hω
    simpa using hω
  · intro L
    rw [Measure.map_map L.continuous.measurable hU.1]
    exact hU.2.2 L

/-- Directional form of Lemma 6.7: `E[f(x+δU)⟪U,w⟫] = (δ/n) · d/dt f̂_δ(x + t w)|_{t=0}`. -/
theorem smoothed_hasDerivAt_law {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ)
    (x w : EuclideanSpace ℝ (Fin n))
    (U : Ω → EuclideanSpace ℝ (Fin n)) (hU : IsUniformOnUnitSphere Prob U) :
    HasDerivAt (fun t : ℝ => SmoothedFunction f δ (x + t • w))
      ((n / δ) * ∫ ω, f (x + δ • U ω) * ⟪U ω, w⟫ ∂Prob) 0 := by
  have h := smoothed_hasDerivAt hn f hf δ hδ x w
  rw [← law_eq_sphereMeasure hn U hU,
    integral_map hU.1.aemeasurable (by fun_prop : Continuous fun y => f (x + δ • y) * ⟪y, w⟫).aestronglyMeasurable] at h
  exact h

end FKM



open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace FKM
open OnlineConvexOpt.FirstOrder

variable {n : ℕ}

theorem proj_inner {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {y p : EuclideanSpace ℝ (Fin n)} (h : IsMetricProjection C y p) :
    ∀ z ∈ C, ⟪y - p, z - p⟫ ≤ 0 := by
  have hinf : ‖y - p‖ = ⨅ w : C, ‖y - w‖ := by
    apply le_antisymm
    · have : Nonempty C := ⟨⟨p, h.1⟩⟩
      exact le_ciInf fun w => by simpa [dist_eq_norm] using h.2 w w.2
    · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨p, h.1⟩ : C)
  exact (norm_eq_iInf_iff_real_inner_le_zero hC h.1).1 hinf

theorem proj_le {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {y p z : EuclideanSpace ℝ (Fin n)} (h : IsMetricProjection C y p) (hz : z ∈ C) :
    ‖p - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
  have h1 := proj_inner hC h z hz
  have : y - z = (y - p) + (p - z) := by abel
  rw [this, norm_add_sq_real]
  have : ⟪y - p, p - z⟫ = -⟪y - p, z - p⟫ := by
    rw [← inner_neg_right, neg_sub]
  nlinarith [sq_nonneg ‖y - p‖]

theorem proj_unique {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {y p p' : EuclideanSpace ℝ (Fin n)} (h : IsMetricProjection C y p)
    (h' : IsMetricProjection C y p') : p = p' := by
  have h1 := proj_inner hC h p' h'.1
  have h2 := proj_inner hC h' p h.1
  have : ‖p' - p‖ ^ 2 = ⟪y - p, p' - p⟫ + ⟪y - p', p - p'⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have : p - p' = -(p' - p) := by abel
    rw [this, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    congr 1; abel
  have : ‖p' - p‖ ^ 2 ≤ 0 := by linarith
  have : ‖p' - p‖ = 0 := by nlinarith [norm_nonneg (p' - p)]
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this.symm

theorem proj_nonexp {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {y y' p p' : EuclideanSpace ℝ (Fin n)} (h : IsMetricProjection C y p)
    (h' : IsMetricProjection C y' p') : ‖p - p'‖ ≤ ‖y - y'‖ := by
  have h1 := proj_inner hC h p' h'.1
  have h2 := proj_inner hC h' p h.1
  have key : ‖p - p'‖ ^ 2 ≤ ⟪y - y', p - p'⟫ := by
    have e1 : ⟪y - y', p - p'⟫ = ‖p - p'‖ ^ 2 - ⟪y - p, p' - p⟫ - ⟪y' - p', p - p'⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have : p' - p = -(p - p') := by abel
      rw [this, inner_neg_right]
      have : y - y' = (p - p') + (y - p) - (y' - p') := by abel
      rw [this, inner_sub_left, inner_add_left]
      ring
    linarith
  have hcs := real_inner_le_norm (y - y') (p - p')
  by_cases hz : ‖p - p'‖ = 0
  · rw [hz]; exact norm_nonneg _
  · have hpos : 0 < ‖p - p'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith

theorem proj_exists {C : Set (EuclideanSpace ℝ (Fin n))} (hcl : IsClosed C) (hne : C.Nonempty)
    (y : EuclideanSpace ℝ (Fin n)) : ∃ p, IsMetricProjection C y p := by
  obtain ⟨p, hp, hd⟩ := hcl.exists_infDist_eq_dist hne y
  refine ⟨p, hp, fun z hz => ?_⟩
  rw [← hd]
  exact infDist_le_dist_of_mem hz

end FKM


open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace FKM
open OnlineConvexOpt.BanditConvex

variable {n : ℕ}

theorem cball_vol_pos (hn : 0 < n) :
    0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  have := Module.nontrivial_of_finrank_pos this
  exact ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne

theorem smoothed_sub_eq (hn : 0 < n) (g h : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Continuous g)
    (hh : Continuous h) (δ : ℝ) (a b : EuclideanSpace ℝ (Fin n)) :
    SmoothedFunction g δ a - SmoothedFunction h δ b =
      (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal⁻¹ *
        ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, (g (a + δ • v) - h (b + δ • v)) := by
  unfold SmoothedFunction
  rw [← mul_sub, integral_sub]
  · exact (hg.comp (continuous_const.add (continuous_const_smul δ))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  · exact (hh.comp (continuous_const.add (continuous_const_smul δ))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)

/-- Averages over the unit ball of functions bounded by `C` are bounded by `C`. -/
theorem avg_le (hn : 0 < n) (k : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ)
    (hk : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |k v| ≤ C) :
    |(volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal⁻¹ *
        ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, k v| ≤ C := by
  have hc := cball_vol_pos hn
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_closedBall_lt_top
    (f := k) (C := C) (fun v hv => by rw [Real.norm_eq_abs]; exact hk v hv)
  rw [abs_mul, abs_inv, abs_of_pos hc]
  rw [Real.norm_eq_abs] at h1
  have : (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal =
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := rfl
  rw [← this] at h1
  rw [inv_mul_le_iff₀ hc]
  linarith [mul_comm C (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal]

theorem smoothed_lip (hn : 0 < n) (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Continuous g)
    (G : ℝ) (hG : ∀ a b, |g a - g b| ≤ G * ‖a - b‖) (δ : ℝ) (a b : EuclideanSpace ℝ (Fin n)) :
    |SmoothedFunction g δ a - SmoothedFunction g δ b| ≤ G * ‖a - b‖ := by
  rw [smoothed_sub_eq hn g g hg hg]
  apply avg_le hn
  intro v _
  have := hG (a + δ • v) (b + δ • v)
  rwa [add_sub_add_right_eq_sub] at this

theorem smoothed_near (hn : 0 < n) (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Continuous g)
    (G : ℝ) (hG0 : 0 ≤ G) (hG : ∀ a b, |g a - g b| ≤ G * ‖a - b‖) (δ : ℝ) (hδ : 0 ≤ δ)
    (a : EuclideanSpace ℝ (Fin n)) :
    |SmoothedFunction g δ a - g a| ≤ G * δ := by
  have hc := cball_vol_pos hn
  have e : g a = SmoothedFunction (fun _ => g a) δ a := by
    unfold SmoothedFunction
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc]
    have : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := rfl
    rw [this, inv_mul_cancel₀ hc.ne', one_mul]
  rw [e, smoothed_sub_eq hn g _ hg continuous_const]
  apply avg_le hn
  intro v hv
  have := hG (a + δ • v) a
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ] at this
  have hv' : ‖v‖ ≤ 1 := by simpa using hv
  calc |g (a + δ • v) - g a| ≤ G * (δ * ‖v‖) := this
    _ ≤ G * δ := by gcongr; nlinarith

theorem smoothed_bdd (hn : 0 < n) (g : EuclideanSpace ℝ (Fin n) → ℝ) (hgb : ∀ y, |g y| ≤ 1)
    (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) : |SmoothedFunction g δ a| ≤ 1 :=
  avg_le hn _ 1 fun v _ => hgb _

/-- Convexity of the smoothed function along points whose `δ`-balls stay in `K`. -/
theorem smoothed_convex (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ConvexOn ℝ K f) (hg : Continuous g)
    (hfg : ∀ y ∈ K, f y = g y) (δ : ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (ha : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, a + δ • v ∈ K)
    (hb : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, b + δ • v ∈ K)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    SmoothedFunction g δ (s • a + (1 - s) • b) ≤
      s * SmoothedFunction g δ a + (1 - s) * SmoothedFunction g δ b := by
  have hc := cball_vol_pos hn
  unfold SmoothedFunction
  have hint : ∀ c : EuclideanSpace ℝ (Fin n),
      IntegrableOn (fun v => g (c + δ • v)) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := fun c =>
    (hg.comp (continuous_const.add (continuous_const_smul δ))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have key : ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g (s • a + (1 - s) • b + δ • v) ≤
      ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, (s * g (a + δ • v) + (1 - s) * g (b + δ • v)) := by
    refine setIntegral_mono_on (hint _) (((hint a).const_mul s).add ((hint b).const_mul (1 - s)))
      measurableSet_closedBall fun v hv => ?_
    have e : s • a + (1 - s) • b + δ • v = s • (a + δ • v) + (1 - s) • (b + δ • v) := by
      rw [smul_add, smul_add, smul_smul, smul_smul]
      have : δ • v = (s * δ) • v + ((1 - s) * δ) • v := by rw [← add_smul]; ring_nf
      rw [this]; abel
    rw [e, ← hfg _ (ha v hv), ← hfg _ (hb v hv), ← hfg]
    · exact hf.2 (ha v hv) (hb v hv) hs0 (by linarith) (by ring)
    · exact hf.1 (ha v hv) (hb v hv) hs0 (by linarith) (by ring)
  rw [integral_add ((hint a).const_mul s) ((hint b).const_mul (1 - s)), integral_const_mul,
    integral_const_mul] at key
  have hc' : 0 ≤ (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key hc']

/-- Subgradient inequality from convexity along a segment and a derivative at an endpoint. -/
theorem slope_bound (φ : ℝ → ℝ) (D : ℝ) (hφ : HasDerivAt φ D 0)
    (hconv : ∀ s, 0 ≤ s → s ≤ 1 → φ (-s) ≤ s * φ (-1) + (1 - s) * φ 0) :
    φ 0 - φ (-1) ≤ D := by
  have ht := hφ.tendsto_slope_zero_left
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
  have h1 := hconv (-t) (by linarith [ht.2]) (by linarith [ht.1])
  simp only [neg_neg] at h1
  rw [zero_add, smul_eq_mul]
  have htn : t < 0 := ht.2
  rw [show t⁻¹ * (φ t - φ 0) = (φ t - φ 0) / t by ring, le_div_iff_of_neg htn]
  nlinarith

end FKM


open MeasureTheory Metric Set ProbabilityTheory
open scoped RealInnerProductSpace Pointwise

namespace FKM
open OnlineConvexOpt.BanditConvex OnlineConvexOpt.FirstOrder

theorem final_arith (n D G τ : ℝ) (hn : 1 ≤ n) (hD : 2 ≤ D) (hG : 1 ≤ G) (hτ : 1 ≤ τ) :
    τ ^ 4 * (3 * G * (1 / τ) + G * (1 / τ) * D) +
      (D ^ 2 + (D / (n * τ ^ 3)) ^ 2 * τ ^ 4 * (n / (1 / τ)) ^ 2) / (2 * (D / (n * τ ^ 3))) ≤
      9 * n * D * G * τ ^ 3 := by
  have hτ0 : 0 < τ := by linarith
  have hn0 : 0 < n := by linarith
  have hD0 : 0 < D := by linarith
  have e1 : τ ^ 4 * (3 * G * (1 / τ) + G * (1 / τ) * D) = (3 * G + G * D) * τ ^ 3 := by
    field_simp
  have e2 : (D ^ 2 + (D / (n * τ ^ 3)) ^ 2 * τ ^ 4 * (n / (1 / τ)) ^ 2) / (2 * (D / (n * τ ^ 3))) =
      n * D * τ ^ 3 := by
    field_simp
    ring
  rw [e1, e2]
  have hτ3 : 0 < τ ^ 3 := by positivity
  have : 3 * G + G * D + n * D ≤ 9 * n * D * G := by nlinarith [mul_nonneg (sub_nonneg.2 hG) hD0.le]
  nlinarith

theorem fkm_main
    {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    (K Kδ : Set (EuclideanSpace ℝ (Fin n))) (hKconv : Convex ℝ K) (hKclosed : IsClosed K)
    (hKball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K)
    (D G : ℝ) (hDpos : 0 < D) (hG1 : 1 ≤ G)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (T : ℕ) (hT : 1 ≤ T)
    (η δ : ℝ) (hη : η = D / ((n : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ)))
    (hδ : δ = 1 / (T : ℝ) ^ (1 / 4 : ℝ))
    (hKδ : Kδ = (1 - δ) • K)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hfconv : ∀ t, ConvexOn ℝ K (f t))
    (hfG : ∀ t, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * dist x y)
    (hfbdd : ∀ t, ∀ x ∈ K, |f t x| ≤ 1)
    (x y u g : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hx0 : ∀ ω, x 0 ω = 0)
    (hu : ∀ t, IsUniformOnUnitSphere Prob (u t))
    (huind : ProbabilityTheory.iIndepFun u Prob)
    (hy : ∀ t ω, y t ω = x t ω + δ • u t ω)
    (hg : ∀ t ω, g t ω = ((n : ℝ) / δ * f t (y t ω)) • u t ω)
    (hstep : ∀ t ω,
      OnlineConvexOpt.FirstOrder.IsMetricProjection Kδ (x t ω - η • g t ω) (x (t + 1) ω))
    (hint : ∀ t, Integrable (fun ω => f t (y t ω)) Prob) :
    (∑ t ∈ Finset.range T, ∫ ω, f t (y t ω) ∂Prob) -
        sInf ((fun z => ∑ t ∈ Finset.range T, f t z) '' K) ≤
      9 * n * D * G * (T : ℝ) ^ (3 / 4 : ℝ) := by
  ------------------------------------------------------------------ constants
  have hT0 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set τ : ℝ := (T : ℝ) ^ (1 / 4 : ℝ) with hτdef
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hT0 (by norm_num)
  have hτ0 : 0 < τ := by linarith
  have hT4 : (T : ℝ) = τ ^ 4 := by
    rw [hτdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hT34 : (T : ℝ) ^ (3 / 4 : ℝ) = τ ^ 3 := by
    rw [hτdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hδτ : δ = 1 / τ := hδ
  have hδpos : 0 < δ := by rw [hδτ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδτ, div_le_one hτ0]; exact hτ1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hηpos : 0 < η := by rw [hη, hT34]; positivity
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := hKball (mem_closedBall_self zero_le_one)
  have hD2 : 2 ≤ D := by
    set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have h1 : e ∈ K := hKball (by simp [he])
    have h2 : -e ∈ K := hKball (by simp [he])
    have := hD e h1 (-e) h2
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e, norm_smul, he] at this
    norm_num at this; linarith
  have hnormK : ∀ a ∈ K, ‖a‖ ≤ D := fun a ha => by
    simpa [dist_zero_right] using hD a ha 0 h0K
  ------------------------------------------------------------------ the shrunk set
  have hKδK : Kδ ⊆ K := by
    rw [hKδ]
    rintro _ ⟨a, ha, rfl⟩
    exact hKconv.smul_mem_of_zero_mem h0K ha ⟨by linarith, by linarith⟩
  have hKδconv : Convex ℝ Kδ := by rw [hKδ]; exact hKconv.smul _
  have h0Kδ : (0 : EuclideanSpace ℝ (Fin n)) ∈ Kδ := by
    rw [hKδ]; exact ⟨0, h0K, smul_zero _⟩
  have hKδclosed : IsClosed Kδ := by
    rw [hKδ]
    by_cases h1 : 1 - δ = 0
    · rw [h1, zero_smul_set ⟨0, h0K⟩]; exact isClosed_singleton
    · exact hKclosed.smul_of_ne_zero h1
  have hball : ∀ a ∈ Kδ, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, a + δ • v ∈ K := by
    intro a ha v hv
    rw [hKδ] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    exact hKconv (hk) (hKball hv) (by linarith) hδpos.le (by ring)
  have hdiamδ : ∀ a ∈ Kδ, ∀ b ∈ Kδ, ‖a - b‖ ≤ D := fun a ha b hb => by
    rw [← dist_eq_norm]; exact hD a (hKδK ha) b (hKδK hb)
  ------------------------------------------------------------------ extension of the costs
  have hext : ∀ t, ∃ fb : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ a b, |fb a - fb b| ≤ G * ‖a - b‖) ∧ (∀ a ∈ K, f t a = fb a) ∧ (∀ a, |fb a| ≤ 1) := by
    intro t
    have hL : LipschitzOnWith (Real.toNNReal G) (f t) K := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq]
      exact hfG t a ha b hb
    obtain ⟨g0, hg0L, hg0eq⟩ := hL.extend_real
    refine ⟨fun a => (projIcc (-1 : ℝ) 1 (by norm_num) (g0 a) : ℝ), ?_, ?_, ?_⟩
    · intro a b
      have h1 := ((LipschitzWith.projIcc (by norm_num : (-1 : ℝ) ≤ 1)).comp hg0L).dist_le_mul a b
      rw [one_mul, Real.coe_toNNReal _ (by linarith)] at h1
      rw [← Real.dist_eq, ← dist_eq_norm]
      exact h1
    · intro a ha
      show f t a = (projIcc (-1 : ℝ) 1 (by norm_num) (g0 a) : ℝ)
      rw [← hg0eq ha, projIcc_of_mem]
      exact abs_le.1 (hfbdd t a ha)
    · intro a
      exact abs_le.2 (projIcc (-1 : ℝ) 1 (by norm_num) (g0 a)).2
  choose fb hfbL hfbeq hfbb using hext
  have hfbc : ∀ t, Continuous (fb t) := fun t =>
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal G) fun a b => by
      rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, dist_eq_norm]; exact hfbL t a b).continuous
  ------------------------------------------------------------------ projection map
  have hPex : ∀ z, ∃ p, IsMetricProjection Kδ z p := proj_exists hKδclosed ⟨0, h0Kδ⟩
  choose P hPp using hPex
  have hPc : Continuous P := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact proj_nonexp hKδconv (hPp a) (hPp b)
  ------------------------------------------------------------------ the clean process
  set Ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t a v => P (a - η • (((n : ℝ) / δ * fb t (a + δ • v)) • v)) with hΨdef
  have hΨc : ∀ t, Continuous (Function.uncurry (Ψ t)) := by
    intro t
    have := hfbc t
    simp only [hΨdef]
    fun_prop
  have hΨ : ∀ t, Measurable (Function.uncurry (Ψ t)) := fun t => (hΨc t).measurable
  have hum : ∀ t, Measurable (u t) := fun t => (hu t).1
  set xc := recProc (0 : EuclideanSpace ℝ (Fin n)) Ψ u with hxcdef
  have hxc0 : ∀ ω, xc 0 ω = 0 := fun ω => rfl
  have hxcs : ∀ t ω, xc (t + 1) ω = Ψ t (xc t ω) (u t ω) := fun t ω => rfl
  have hxcK : ∀ t ω, xc t ω ∈ Kδ := by
    intro t ω
    cases t with
    | zero => rw [hxc0]; exact h0Kδ
    | succ t => rw [hxcs]; exact (hPp _).1
  have hxcm : ∀ t, Measurable (xc t) := recProc_measurable 0 Ψ hΨ u hum
  have hxcind : ∀ t, IndepFun (xc t) (u t) Prob := recProc_indepFun 0 Ψ hΨ u hum huind
  ------------------------------------------------------------------ the good event
  have hgood : ∀ᵐ ω ∂Prob, ∀ t, ‖u t ω‖ = 1 := by
    rw [ae_all_iff]
    intro t
    filter_upwards [(hu t).2.1] with ω hω
    simpa using hω
  have hagree : ∀ᵐ ω ∂Prob, ∀ t, x t ω = xc t ω := by
    filter_upwards [hgood] with ω hω
    intro t
    induction t with
    | zero => rw [hx0, hxc0]
    | succ t ih =>
      rw [hxcs]
      apply proj_unique hKδconv (hstep t ω)
      have hyK : y t ω ∈ K := by
        rw [hy, ih]; exact hball _ (hxcK t ω) _ (by simp [hω t])
      have : x t ω - η • g t ω = xc t ω - η • (((n : ℝ) / δ * fb t (xc t ω + δ • u t ω)) • u t ω) := by
        rw [hg, hfbeq t _ hyK, hy, ih]
      rw [this]
      exact hPp _
  ------------------------------------------------------------------ smoothed costs
  set F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun t => SmoothedFunction (fb t) δ with hFdef
  have hFc : ∀ t, Continuous (F t) := fun t =>
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal G) fun a b => by
      rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, dist_eq_norm]
      exact smoothed_lip hn (fb t) (hfbc t) G (hfbL t) δ a b).continuous
  have hFb : ∀ t a, |F t a| ≤ 1 := fun t a => smoothed_bdd hn (fb t) (hfbb t) δ a
  set ghat : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun t ω => ((n : ℝ) / δ * fb t (xc t ω + δ • u t ω)) • u t ω with hghat
  have hnδ : 0 < (n : ℝ) / δ := by positivity
  have hghat_norm : ∀ᵐ ω ∂Prob, ∀ t, ‖ghat t ω‖ ≤ n / δ := by
    filter_upwards [hgood] with ω hω t
    simp only [hghat, norm_smul, hω t, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hnδ]
    have := hfbb t (xc t ω + δ • u t ω)
    nlinarith
  ------------------------------------------------------------------ one round, in expectation
  have hround : ∀ z ∈ Kδ, ∀ t, (∫ ω, F t (xc t ω) ∂Prob) - F t z ≤
      ∫ ω, ⟪ghat t ω, xc t ω - z⟫ ∂Prob := by
    intro z hz t
    set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun a v => (n : ℝ) / δ * fb t (a + δ • v) * ⟪v, a - z⟫ with hhdef
    have hhc : Continuous (Function.uncurry h) := by
      have := hfbc t
      simp only [hhdef]
      fun_prop
    have e1 : (fun ω => ⟪ghat t ω, xc t ω - z⟫) = fun ω => h (xc t ω) (u t ω) := by
      funext ω; simp only [hghat, hhdef, real_inner_smul_left]
    have hbd : ∀ a ∈ Kδ, ∀ v, ‖v‖ = 1 → ‖h a v‖ ≤ n / δ * D := by
      intro a ha v hv
      simp only [hhdef, Real.norm_eq_abs, abs_mul, abs_of_pos hnδ]
      have h1 := hfbb t (a + δ • v)
      have h2 := abs_real_inner_le_norm v (a - z)
      rw [hv, one_mul] at h2
      have h3 := hdiamδ a ha z hz
      have h4 : |⟪v, a - z⟫| ≤ D := h2.trans h3
      calc (n : ℝ) / δ * |fb t (a + δ • v)| * |⟪v, a - z⟫| ≤ n / δ * 1 * D := by gcongr
        _ = n / δ * D := by ring
    have hInt1 : Integrable (fun ω => h (xc t ω) (u t ω)) Prob := by
      refine Integrable.of_bound (hhc.measurable.comp ((hxcm t).prodMk (hum t))).aestronglyMeasurable
        (n / δ * D) ?_
      filter_upwards [hgood] with ω hω
      exact hbd _ (hxcK t ω) _ (hω t)
    rw [e1, integral_indepFun_comp (hxcm t) (hum t) (hxcind t) h hhc.stronglyMeasurable hInt1]
    -- the inner expectation is a directional derivative of the smoothed cost
    have hnu : ∀ᵐ v ∂(Prob.map (u t)), ‖v‖ = 1 := by
      rw [ae_map_iff (hum t).aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
      filter_upwards [hgood] with ω hω; exact hω t
    have hDir : ∀ a ∈ Kδ, F t a - F t z ≤ ∫ v, h a v ∂(Prob.map (u t)) := by
      intro a ha
      have hd := smoothed_hasDerivAt_law hn (fb t) (hfbc t) δ hδpos a (a - z) (u t) (hu t)
      have hcont : Continuous (h a) := hhc.comp (Continuous.prodMk continuous_const continuous_id)
      rw [integral_map (hum t).aemeasurable hcont.aestronglyMeasurable]
      have e2 : ∫ ω, h a (u t ω) ∂Prob =
          (n : ℝ) / δ * ∫ ω, fb t (a + δ • u t ω) * ⟪u t ω, a - z⟫ ∂Prob := by
        simp only [hhdef, mul_assoc]; rw [integral_const_mul]
      rw [e2]
      have hsb := slope_bound (fun s : ℝ => F t (a + s • (a - z))) _ hd ?_
      · simpa using hsb
      · intro s hs0 hs1
        have e3 : a + (-s) • (a - z) = s • z + (1 - s) • a := by
          rw [neg_smul, smul_sub, sub_smul, one_smul]; abel
        have e4 : a + (-1 : ℝ) • (a - z) = z := by
          rw [neg_smul, one_smul]; abel
        simp only [e3, e4, zero_smul, add_zero]
        exact smoothed_convex hn (f t) (fb t) (hfconv t) (hfbc t) (hfbeq t) δ z a
          (hball z hz) (hball a ha) s hs0 hs1
    have hmeasI : StronglyMeasurable (fun a => ∫ v, h a v ∂(Prob.map (u t))) :=
      hhc.stronglyMeasurable.integral_prod_right'
    have hInt2 : Integrable (fun ω => ∫ v, h (xc t ω) v ∂(Prob.map (u t))) Prob := by
      refine Integrable.of_bound (hmeasI.comp_measurable (hxcm t)).aestronglyMeasurable
        (n / δ * D) (ae_of_all _ fun ω => ?_)
      have : IsProbabilityMeasure (Prob.map (u t)) :=
        Measure.isProbabilityMeasure_map (hum t).aemeasurable
      have := norm_integral_le_of_norm_le_const (μ := Prob.map (u t)) (f := h (xc t ω))
        (C := n / δ * D) (by filter_upwards [hnu] with v hv; exact hbd _ (hxcK t ω) v hv)
      simpa using this
    have hInt3 : Integrable (fun ω => F t (xc t ω)) Prob :=
      Integrable.of_bound ((hFc t).measurable.comp (hxcm t)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hFb t _)
    have := integral_mono (f := fun ω => F t (xc t ω) - F t z)
      (hInt3.sub (integrable_const (F t z))) hInt2
      (fun ω => hDir (xc t ω) (hxcK t ω))
    rw [integral_sub hInt3 (integrable_const _), integral_const, probReal_univ, one_smul] at this
    exact this
  ------------------------------------------------------------------ integrability of the linear terms
  have hIP : ∀ z ∈ Kδ, ∀ t, Integrable (fun ω => ⟪ghat t ω, xc t ω - z⟫) Prob := by
    intro z hz t
    have hm : Measurable (fun ω => ⟪ghat t ω, xc t ω - z⟫) := by
      have h1 := hfbc t
      have h2 := hxcm t
      have h3 := hum t
      have hg : Measurable (ghat t) :=
        (measurable_const.mul (h1.measurable.comp (h2.add (h3.const_smul δ)))).smul h3
      exact hg.inner (h2.sub_const z)
    refine Integrable.of_bound hm.aestronglyMeasurable (n / δ * D) ?_
    filter_upwards [hghat_norm] with ω hω
    rw [Real.norm_eq_abs]
    calc |⟪ghat t ω, xc t ω - z⟫| ≤ ‖ghat t ω‖ * ‖xc t ω - z‖ := abs_real_inner_le_norm _ _
      _ ≤ n / δ * D := mul_le_mul (hω t) (hdiamδ _ (hxcK t ω) z hz) (norm_nonneg _) hnδ.le
  ------------------------------------------------------------------ telescoping (OGD)
  have htel : ∀ z ∈ Kδ, ∑ t ∈ Finset.range T, ∫ ω, ⟪ghat t ω, xc t ω - z⟫ ∂Prob ≤
      (D ^ 2 + η ^ 2 * T * (n / δ) ^ 2) / (2 * η) := by
    intro z hz
    have hpath : ∀ ω t, 2 * η * ⟪ghat t ω, xc t ω - z⟫ ≤
        ‖xc t ω - z‖ ^ 2 - ‖xc (t + 1) ω - z‖ ^ 2 + η ^ 2 * ‖ghat t ω‖ ^ 2 := by
      intro ω t
      have h1 := proj_le hKδconv (hPp (xc t ω - η • ghat t ω)) hz
      have e : xc (t + 1) ω = P (xc t ω - η • ghat t ω) := rfl
      rw [← e] at h1
      have e2 : xc t ω - η • ghat t ω - z = (xc t ω - z) - η • ghat t ω := by abel
      rw [e2, norm_sub_sq_real (xc t ω - z) (η • ghat t ω), inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hηpos,
        real_inner_comm] at h1
      nlinarith
    have hsum : ∀ᵐ ω ∂Prob, ∑ t ∈ Finset.range T, ⟪ghat t ω, xc t ω - z⟫ ≤
        (D ^ 2 + η ^ 2 * T * (n / δ) ^ 2) / (2 * η) := by
      filter_upwards [hghat_norm] with ω hω
      rw [le_div_iff₀ (by positivity), Finset.sum_mul]
      have h1 : ∑ t ∈ Finset.range T, ⟪ghat t ω, xc t ω - z⟫ * (2 * η) ≤
          ∑ t ∈ Finset.range T, ((‖xc t ω - z‖ ^ 2 - ‖xc (t + 1) ω - z‖ ^ 2) +
            η ^ 2 * (n / δ) ^ 2) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have := hpath ω t
        have h2 : ‖ghat t ω‖ ^ 2 ≤ (n / δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hω t) 2
        nlinarith [sq_nonneg η]
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t => ‖xc t ω - z‖ ^ 2),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have h3 : ‖xc 0 ω - z‖ ^ 2 ≤ D ^ 2 := by
        have := hdiamδ _ (hxcK 0 ω) z hz
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg ‖xc T ω - z‖]
    rw [← integral_finsetSum _ (fun t _ => hIP z hz t)]
    calc ∫ ω, ∑ t ∈ Finset.range T, ⟪ghat t ω, xc t ω - z⟫ ∂Prob
        ≤ ∫ _ω, (D ^ 2 + η ^ 2 * T * (n / δ) ^ 2) / (2 * η) ∂Prob :=
          integral_mono_ae (integrable_finsetSum _ fun t _ => hIP z hz t) (integrable_const _) hsum
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  ------------------------------------------------------------------ per-round comparison
  have hround2 : ∀ xs ∈ K, ∀ t, ∫ ω, f t (y t ω) ∂Prob ≤
      f t xs + ∫ ω, ⟪ghat t ω, xc t ω - (1 - δ) • xs⟫ ∂Prob + (3 * G * δ + G * δ * D) := by
    intro xs hxs t
    set z := (1 - δ) • xs with hzdef
    have hz : z ∈ Kδ := by rw [hKδ]; exact smul_mem_smul_set hxs
    have hm1 : Measurable (fun ω => fb t (xc t ω + δ • u t ω)) :=
      (hfbc t).measurable.comp ((hxcm t).add ((hum t).const_smul δ))
    have hI1 : Integrable (fun ω => fb t (xc t ω + δ • u t ω)) Prob :=
      Integrable.of_bound hm1.aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfbb t _)
    have hI3 : Integrable (fun ω => F t (xc t ω)) Prob :=
      Integrable.of_bound ((hFc t).measurable.comp (hxcm t)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hFb t _)
    have ha : ∫ ω, f t (y t ω) ∂Prob = ∫ ω, fb t (xc t ω + δ • u t ω) ∂Prob := by
      refine integral_congr_ae ?_
      filter_upwards [hagree, hgood] with ω h1 h2
      rw [hy, h1 t]
      exact hfbeq t _ (hball _ (hxcK t ω) _ (by simp [h2 t]))
    have hb : ∫ ω, fb t (xc t ω + δ • u t ω) ∂Prob ≤ ∫ ω, (F t (xc t ω) + 2 * G * δ) ∂Prob := by
      refine integral_mono_ae hI1 (hI3.add (integrable_const _)) ?_
      filter_upwards [hgood] with ω h2
      have e1 := hfbL t (xc t ω + δ • u t ω) (xc t ω)
      rw [add_sub_cancel_left, norm_smul, h2 t, Real.norm_eq_abs, abs_of_pos hδpos, mul_one] at e1
      have e2 := smoothed_near hn (fb t) (hfbc t) G (by linarith) (hfbL t) δ hδpos.le (xc t ω)
      have := abs_le.1 e1
      have := abs_le.1 e2
      change fb t (xc t ω + δ • u t ω) ≤ F t (xc t ω) + 2 * G * δ
      linarith
    rw [integral_add hI3 (integrable_const _), integral_const, probReal_univ, one_smul] at hb
    have hc := hround z hz t
    have hd1 := smoothed_near hn (fb t) (hfbc t) G (by linarith) (hfbL t) δ hδpos.le z
    have hd2 := hfbeq t z (hKδK hz)
    have hd3 := hfG t z (hKδK hz) xs hxs
    have hzx : dist z xs ≤ δ * D := by
      rw [hzdef, dist_eq_norm, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδpos]
      exact mul_le_mul_of_nonneg_left (hnormK xs hxs) hδpos.le
    have := abs_le.1 hd1
    have := abs_le.1 hd3
    have : G * dist z xs ≤ G * (δ * D) := mul_le_mul_of_nonneg_left hzx (by linarith)
    change ∫ ω, F t (xc t ω) ∂Prob - SmoothedFunction (fb t) δ z ≤ _ at hc
    rw [ha]
    nlinarith
  ------------------------------------------------------------------ summing up
  have hkey : ∀ xs ∈ K, (∑ t ∈ Finset.range T, ∫ ω, f t (y t ω) ∂Prob) -
      9 * n * D * G * (T : ℝ) ^ (3 / 4 : ℝ) ≤ ∑ t ∈ Finset.range T, f t xs := by
    intro xs hxs
    have hz : (1 - δ) • xs ∈ Kδ := by rw [hKδ]; exact smul_mem_smul_set hxs
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => hround2 xs hxs t
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h1
    have h2 := htel _ hz
    have h3 := final_arith n D G τ hn1 hD2 hG1 hτ1
    rw [← hT4, ← hδτ, ← hT34] at h3
    rw [← hη] at h3
    linarith
  have hne : ((fun z => ∑ t ∈ Finset.range T, f t z) '' K).Nonempty := ⟨_, 0, h0K, rfl⟩
  have := le_csInf hne (by rintro _ ⟨xs, hxs, rfl⟩; exact hkey xs hxs)
  linarith

end FKM

open MeasureTheory
open scoped Pointwise
open OnlineConvexOpt.BanditConvex in
theorem solution
    {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    (K Kδ : Set (EuclideanSpace ℝ (Fin n))) (hKconv : Convex ℝ K) (hKclosed : IsClosed K)
    (hKball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K)
    (D G : ℝ) (hDpos : 0 < D) (hG1 : 1 ≤ G)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (T : ℕ) (hT : 1 ≤ T)
    (η δ : ℝ) (hη : η = D / ((n : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ)))
    (hδ : δ = 1 / (T : ℝ) ^ (1 / 4 : ℝ))
    (hKδ : Kδ = (1 - δ) • K)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hfconv : ∀ t, ConvexOn ℝ K (f t))
    (hfG : ∀ t, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * dist x y)
    (hfbdd : ∀ t, ∀ x ∈ K, |f t x| ≤ 1)
    (x y u g : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hx0 : ∀ ω, x 0 ω = 0)
    (hu : ∀ t, IsUniformOnUnitSphere Prob (u t))
    (huind : ProbabilityTheory.iIndepFun u Prob)
    (hy : ∀ t ω, y t ω = x t ω + δ • u t ω)
    (hg : ∀ t ω, g t ω = ((n : ℝ) / δ * f t (y t ω)) • u t ω)
    (hstep : ∀ t ω,
      OnlineConvexOpt.FirstOrder.IsMetricProjection Kδ (x t ω - η • g t ω) (x (t + 1) ω))
    (hint : ∀ t, Integrable (fun ω => f t (y t ω)) Prob) :
    (∑ t ∈ Finset.range T, ∫ ω, f t (y t ω) ∂Prob) -
        sInf ((fun z => ∑ t ∈ Finset.range T, f t z) '' K) ≤
      9 * n * D * G * (T : ℝ) ^ (3 / 4 : ℝ) :=
  FKM.fkm_main hn K Kδ hKconv hKclosed hKball D G hDpos hG1 hD T hT η δ hη hδ hKδ f hfconv hfG
    hfbdd x y u g hx0 hu huind hy hg hstep hint

