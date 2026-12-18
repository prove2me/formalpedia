-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_polynomial_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:10:31.960507+00:00
-- url     : https://prove2.me/submissions/ef716bf3-69f9-44c2-b359-ae257d6e675e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_c7.hex_af.Thm_CarbonPricingTraffic_corollary_4_3_beta

open CarbonPricingTraffic

theorem SmoothPoly.mono_ineq (κ u v : ℝ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ κ * v ≤ v ^ (κ + 1) + betaFn κ * u ^ (κ + 1) := by
  rcases hκ.lt_or_eq with hκp | hκz
  · have hκ1 : (0 : ℝ) < κ + 1 := by linarith
    set p := (κ + 1) / κ with hpdef
    have hp : 0 < p := by positivity
    have hpq : p.HolderConjugate (κ + 1) := ⟨by rw [hpdef]; field_simp, hp, hκ1⟩
    set s := (κ + 1) ^ (-1 / (κ + 1)) with hsdef
    have hs : 0 < s := Real.rpow_pos_of_pos hκ1 _
    have hy := Real.young_inequality_of_nonneg (mul_nonneg hs.le (Real.rpow_nonneg hu κ))
      (div_nonneg hv hs.le) hpq
    have e1 : s * u ^ κ * (v / s) = u ^ κ * v := by field_simp
    have e2 : (s * u ^ κ) ^ p = (κ + 1) ^ (-1 / κ) * u ^ (κ + 1) := by
      rw [Real.mul_rpow hs.le (Real.rpow_nonneg hu κ), ← Real.rpow_mul hu, hsdef,
        ← Real.rpow_mul hκ1.le]
      congr 2
      · rw [hpdef]; field_simp
      · rw [hpdef]; field_simp
    have e3 : (v / s) ^ (κ + 1) = v ^ (κ + 1) * (κ + 1) := by
      rw [Real.div_rpow hv hs.le, hsdef, ← Real.rpow_mul hκ1.le]
      have : -1 / (κ + 1) * (κ + 1) = -1 := by field_simp
      rw [this, Real.rpow_neg_one]; field_simp
    have hb : betaFn κ = κ / ((κ + 1) * (κ + 1) ^ (1 / κ)) := by
      unfold betaFn
      rw [if_neg hκp.ne']
      have hexp : (κ + 1) / κ = 1 + 1 / κ := by field_simp
      rw [hexp, Real.rpow_add hκ1, Real.rpow_one]
    have e4 : (κ + 1) ^ (-1 / κ) = ((κ + 1) ^ (1 / κ))⁻¹ := by
      rw [neg_div, Real.rpow_neg hκ1.le]
    rw [e1, e2, e3] at hy
    have hT : (0 : ℝ) < (κ + 1) ^ (1 / κ) := Real.rpow_pos_of_pos hκ1 _
    have e5 : (κ + 1) ^ (-1 / κ) * u ^ (κ + 1) / p = betaFn κ * u ^ (κ + 1) := by
      rw [e4, hb, hpdef]; field_simp
    have e6 : v ^ (κ + 1) * (κ + 1) / (κ + 1) = v ^ (κ + 1) := by field_simp
    rw [e5, e6] at hy
    linarith
  · subst hκz
    simp [betaFn]

theorem solution (N : Inst) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) :
    IsSmooth N (fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) 1 (betaFn d) := by
  obtain ⟨hb1, hbmono, -⟩ := (corollary_4_3_beta 0 d)
  obtain ⟨hβ0, hβ1⟩ := hb1 hd
  -- `⟨g(x), y⟩ = ∑_κ ∑_e a_{κ,e} ℓ_e(x)^κ ℓ_e(y)`
  have hpair : ∀ x y : N.Flow,
      ∑ ip, (∑ κ ∈ K, ∑ e, δ e ip * (a κ e * (∑ l, δ e l * x l) ^ κ)) * y ip =
        ∑ κ ∈ K, ∑ e, a κ e * (∑ l, δ e l * x l) ^ κ * (∑ l, δ e l * y l) := by
    intro x y
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hℓ : ∀ x ∈ N.feasible, ∀ e, 0 ≤ ∑ l, δ e l * x l := fun x hx e =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hδ e l) (hx.1 l)
  have hself : ∀ x ∈ N.feasible, ∀ κ ∈ K, ∀ e,
      a κ e * (∑ l, δ e l * x l) ^ κ * (∑ l, δ e l * x l) =
        a κ e * (∑ l, δ e l * x l) ^ (κ + 1) := by
    intro x hx κ hκ e
    rw [Real.rpow_add_one' (hℓ x hx e) (by linarith [(hK κ hκ).1])]
    ring
  refine ⟨one_pos, hβ0, hβ1, fun x hx ip => ?_, fun x hx y hy => ?_⟩
  · exact Finset.sum_nonneg fun κ _ => Finset.sum_nonneg fun e _ =>
      mul_nonneg (hδ e ip) (mul_nonneg (ha κ e) (Real.rpow_nonneg (hℓ x hx e) _))
  · rw [hpair x y, hpair y y, hpair x x, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun κ hκ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [hself y hy κ hκ e, hself x hx κ hκ e]
    set u := ∑ l, δ e l * x l
    set v := ∑ l, δ e l * y l
    have hu : 0 ≤ u := hℓ x hx e
    have hv : 0 ≤ v := hℓ y hy e
    have h1 := SmoothPoly.mono_ineq κ u v (hK κ hκ).1 hu hv
    have h2 : betaFn κ ≤ betaFn d := (corollary_4_3_beta κ d).2.1 (hK κ hκ).1 (hK κ hκ).2
    have h3 : betaFn κ * u ^ (κ + 1) ≤ betaFn d * u ^ (κ + 1) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu _)
    have h5 : u ^ κ * v ≤ v ^ (κ + 1) + betaFn d * u ^ (κ + 1) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h5 (ha κ e)
    calc a κ e * u ^ κ * v = a κ e * (u ^ κ * v) := by ring
      _ ≤ a κ e * (v ^ (κ + 1) + betaFn d * u ^ (κ + 1)) := h4
      _ = a κ e * v ^ (κ + 1) + betaFn d * (a κ e * u ^ (κ + 1)) := by ring
