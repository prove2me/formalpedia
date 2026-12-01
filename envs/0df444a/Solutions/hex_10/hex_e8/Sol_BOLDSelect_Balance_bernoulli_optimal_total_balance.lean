-- Prove2me | solution 1 for BOLDSelect.Balance.bernoulli_optimal_total_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:53:05.939497+00:00
-- url     : https://prove2.me/submissions/64bd2960-d916-4722-87fc-30bb2f0d90a7

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Theorems.hex_32.hex_a0.Thm_BOLDSelect_Balance_optimal_total_balance_of_hasFDerivAt

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma b9_psi_nonneg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ x * Real.log (x / y) - x + y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have e : Real.log (x / y) = - Real.log (y / x) := by
    rw [← Real.log_inv, inv_div]
  rw [e]
  have : x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h hx.le
  have e2 : x * (y / x - 1) = y - x := by field_simp
  linarith

lemma b9_psi_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    0 < x * Real.log (x / y) - x + y := by
  have hne : y / x ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hx.ne']; exact fun h => hxy h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx) hne
  have e : Real.log (x / y) = - Real.log (y / x) := by
    rw [← Real.log_inv, inv_div]
  rw [e]
  have : x * Real.log (y / x) < x * (y / x - 1) := mul_lt_mul_of_pos_left h hx
  have e2 : x * (y / x - 1) = y - x := by field_simp
  linarith

lemma b9_K_eq (v θ : ℝ) :
    v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ)) =
      (v * Real.log (v / θ) - v + θ) + ((1 - v) * Real.log ((1 - v) / (1 - θ)) - (1 - v) + (1 - θ)) := by
  ring

lemma b9_min (A B p q v v0 : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hv : 0 < v ∧ v < 1) (hv0 : 0 < v0 ∧ v0 < 1)
    (hrel : (A + B) * (Real.log v0 - Real.log (1 - v0)) =
      A * (Real.log p - Real.log (1 - p)) + B * (Real.log q - Real.log (1 - q))) :
    A * (v0 * Real.log (v0 / p) + (1 - v0) * Real.log ((1 - v0) / (1 - p))) +
      B * (v0 * Real.log (v0 / q) + (1 - v0) * Real.log ((1 - v0) / (1 - q))) ≤
    A * (v * Real.log (v / p) + (1 - v) * Real.log ((1 - v) / (1 - p))) +
      B * (v * Real.log (v / q) + (1 - v) * Real.log ((1 - v) / (1 - q))) := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have hv1 : 0 < 1 - v := by linarith [hv.2]
  have hv01 : 0 < 1 - v0 := by linarith [hv0.2]
  have hAB : 0 < A + B := by linarith
  have k1 := b9_psi_nonneg v v0 hv.1 hv0.1
  have k2 := b9_psi_nonneg (1 - v) (1 - v0) hv1 hv01
  rw [Real.log_div hv.1.ne' hv0.1.ne'] at k1
  rw [Real.log_div hv1.ne' hv01.ne'] at k2
  rw [Real.log_div hv0.1.ne' hp.1.ne', Real.log_div hv01.ne' hp1.ne', Real.log_div hv0.1.ne' hq.1.ne',
    Real.log_div hv01.ne' hq1.ne', Real.log_div hv.1.ne' hp.1.ne', Real.log_div hv1.ne' hp1.ne',
    Real.log_div hv.1.ne' hq.1.ne', Real.log_div hv1.ne' hq1.ne']
  have e : A * (v * (Real.log v - Real.log p) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p))) +
      B * (v * (Real.log v - Real.log q) + (1 - v) * (Real.log (1 - v) - Real.log (1 - q))) -
      (A * (v0 * (Real.log v0 - Real.log p) + (1 - v0) * (Real.log (1 - v0) - Real.log (1 - p))) +
      B * (v0 * (Real.log v0 - Real.log q) + (1 - v0) * (Real.log (1 - v0) - Real.log (1 - q)))) =
      (A + B) * ((v * (Real.log v - Real.log v0) - v + v0) +
        ((1 - v) * (Real.log (1 - v) - Real.log (1 - v0)) - (1 - v) + (1 - v0))) := by
    linear_combination (v - v0) * hrel
  nlinarith [mul_nonneg hAB.le (add_nonneg k1 k2)]

lemma b9_sig (L : ℝ) :
    0 < Real.exp L / (1 + Real.exp L) ∧ Real.exp L / (1 + Real.exp L) < 1 ∧
      Real.log (Real.exp L / (1 + Real.exp L)) - Real.log (1 - Real.exp L / (1 + Real.exp L)) = L := by
  have he := Real.exp_pos L
  have h1 : 0 < 1 + Real.exp L := by linarith
  have e1 : 1 - Real.exp L / (1 + Real.exp L) = 1 / (1 + Real.exp L) := by field_simp; ring
  refine ⟨by positivity, by rw [div_lt_one h1]; linarith, ?_⟩
  rw [e1, Real.log_div he.ne' h1.ne', Real.log_div one_ne_zero h1.ne', Real.log_exp, Real.log_one]
  ring

/-- the sigmoid is strictly increasing and inverts the logit -/
lemma b9_lt_sig (q L : ℝ) (hq : 0 < q ∧ q < 1) (h : Real.log q - Real.log (1 - q) < L) :
    q < Real.exp L / (1 + Real.exp L) := by
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have he := Real.exp_pos L
  rw [← Real.log_div hq.1.ne' hq1.ne'] at h
  have := Real.exp_lt_exp.2 h
  rw [Real.exp_log (div_pos hq.1 hq1), div_lt_iff₀ hq1] at this
  rw [lt_div_iff₀ (by linarith)]; nlinarith

lemma b9_sig_lt (p L : ℝ) (hp : 0 < p ∧ p < 1) (h : L < Real.log p - Real.log (1 - p)) :
    Real.exp L / (1 + Real.exp L) < p := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have he := Real.exp_pos L
  rw [← Real.log_div hp.1.ne' hp1.ne'] at h
  have := Real.exp_lt_exp.2 h
  rw [Real.exp_log (div_pos hp.1 hp1), lt_div_iff₀ hp1] at this
  rw [div_lt_iff₀ (by linarith)]; nlinarith

lemma b13_fderiv {M : ℕ} (xstar x : Fin M) (hx : x ≠ xstar) (m1 m2 : ℝ)
    (hm1 : 0 < m1 ∧ m1 < 1) (hm2 : 0 < m2 ∧ m2 < 1) (α : Fin M → ℝ) (ha : 0 < α xstar)
    (ht : 0 < α x) :
    HasFDerivAt (fun γ : Fin M → ℝ => γ xstar * ((Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)))) * Real.log ((Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)))) / m1) + (1 - (Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x))))) * Real.log ((1 - (Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x))))) / (1 - m1))) + γ x * ((Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)))) * Real.log ((Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)))) / m2) + (1 - (Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x))))) * Real.log ((1 - (Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x))))) / (1 - m2))))
      (((Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)) / (1 + Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)))) * Real.log ((Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)) / (1 + Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)))) / m1) + (1 - (Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)) / (1 + Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x))))) * Real.log ((1 - (Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)) / (1 + Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x))))) / (1 - m1))) • ContinuousLinearMap.proj xstar + ((Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)) / (1 + Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)))) * Real.log ((Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)) / (1 + Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)))) / m2) + (1 - (Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)) / (1 + Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x))))) * Real.log ((1 - (Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x)) / (1 + Real.exp ((α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) / (α xstar + α x))))) / (1 - m2))) • ContinuousLinearMap.proj x :
        (Fin M → ℝ) →L[ℝ] ℝ) α := by
  have hm1' : 0 < 1 - m1 := by linarith [hm1.2]
  have hm2' : 0 < 1 - m2 := by linarith [hm2.2]
  set LS : (Fin M → ℝ) →L[ℝ] ℝ := (1 : ℝ) • ContinuousLinearMap.proj xstar +
    (1 : ℝ) • ContinuousLinearMap.proj x with hLS
  set LA : (Fin M → ℝ) →L[ℝ] ℝ := (Real.log m1 - Real.log (1 - m1)) • ContinuousLinearMap.proj xstar +
    (Real.log m2 - Real.log (1 - m2)) • ContinuousLinearMap.proj x with hLA
  set LB : (Fin M → ℝ) →L[ℝ] ℝ := Real.log (1 - m1) • ContinuousLinearMap.proj xstar +
    Real.log (1 - m2) • ContinuousLinearMap.proj x with hLB
  have eS : ∀ γ : Fin M → ℝ, LS γ = γ xstar + γ x := fun γ => by simp [hLS]
  have eA : ∀ γ : Fin M → ℝ, LA γ =
      γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2)) :=
    fun γ => by simp [hLA]; ring
  have eB : ∀ γ : Fin M → ℝ, LB γ = γ xstar * Real.log (1 - m1) + γ x * Real.log (1 - m2) :=
    fun γ => by simp [hLB]; ring
  have hS0 : 0 < LS α := by rw [eS]; positivity
  have key : ∀ L : ℝ, Real.log (Real.exp L / (1 + Real.exp L)) = L - Real.log (1 + Real.exp L) ∧
      Real.log (1 - Real.exp L / (1 + Real.exp L)) = - Real.log (1 + Real.exp L) := by
    intro L
    have h1 : 0 < 1 + Real.exp L := by positivity
    have e1 : 1 - Real.exp L / (1 + Real.exp L) = 1 / (1 + Real.exp L) := by field_simp; ring
    rw [e1, Real.log_div (Real.exp_pos _).ne' h1.ne', Real.log_div one_ne_zero h1.ne', Real.log_exp,
      Real.log_one]
    exact ⟨rfl, by ring⟩
  have pos : ∀ L : ℝ, 0 < Real.exp L / (1 + Real.exp L) ∧ 0 < 1 - Real.exp L / (1 + Real.exp L) := by
    intro L
    have h1 : 0 < 1 + Real.exp L := by positivity
    refine ⟨by positivity, ?_⟩
    have : Real.exp L / (1 + Real.exp L) < 1 := by rw [div_lt_one h1]; linarith
    linarith
  have hev : (fun γ : Fin M → ℝ => γ xstar * ((Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)))) * Real.log ((Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)))) / m1) + (1 - (Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x))))) * Real.log ((1 - (Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x))))) / (1 - m1))) + γ x * ((Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)))) * Real.log ((Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)))) / m2) + (1 - (Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x))))) * Real.log ((1 - (Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x)) / (1 + Real.exp ((γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) / (γ xstar + γ x))))) / (1 - m2)))) =ᶠ[𝓝 α]
      fun γ => -(LS γ * Real.log (1 + Real.exp (LA γ * (LS γ)⁻¹))) - LB γ := by
    have h1 : ∀ᶠ γ in 𝓝 α, 0 < LS γ := LS.continuous.continuousAt.eventually (lt_mem_nhds hS0)
    filter_upwards [h1] with γ g1
    rw [eS] at g1
    rw [eS, eA, eB, ← div_eq_mul_inv]
    set c := (γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2))) /
      (γ xstar + γ x) with hcdef
    have hc : (γ xstar + γ x) * c =
        γ xstar * (Real.log m1 - Real.log (1 - m1)) + γ x * (Real.log m2 - Real.log (1 - m2)) := by
      rw [hcdef]; field_simp
    obtain ⟨p1, p2⟩ := pos c
    obtain ⟨k1, k2⟩ := key c
    rw [Real.log_div p1.ne' hm1.1.ne', Real.log_div p2.ne' hm1'.ne', Real.log_div p1.ne' hm2.1.ne',
      Real.log_div p2.ne' hm2'.ne', k1, k2]
    linear_combination (Real.exp c / (1 + Real.exp c)) * hc
  have hI : HasFDerivAt (fun γ : Fin M → ℝ => (LS γ)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((LS α) ^ 2)⁻¹)).comp LS) α :=
    (hasFDerivAt_inv hS0.ne').comp α LS.hasFDerivAt
  have hA : HasFDerivAt (fun γ : Fin M → ℝ => LA γ) LA α := LA.hasFDerivAt
  have hS : HasFDerivAt (fun γ : Fin M → ℝ => LS γ) LS α := LS.hasFDerivAt
  have hE := ((hasFDerivAt_const (1 : ℝ) α).add (hA.mul hI).exp).log
    (by positivity : (1 : ℝ) + Real.exp (((fun γ => LA γ) * fun γ => (LS γ)⁻¹) α) ≠ 0)
  have hd := (hS.mul hE).neg.sub LB.hasFDerivAt
  refine (hd.congr_fderiv ?_).congr_of_eventuallyEq hev
  ext δ
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, Pi.mul_apply, Pi.add_apply, zero_add]
  rw [eS δ, eA δ, eB δ]
  rw [eS α] at hS0 ⊢; rw [eA α]
  set c := (α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) /
    (α xstar + α x) with hcdef
  have e : (α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2))) *
      (α xstar + α x)⁻¹ = c := by rw [hcdef, div_eq_mul_inv]
  rw [e]
  have hS0' : α xstar + α x ≠ 0 := hS0.ne'
  have hc : (α xstar + α x) * c =
      α xstar * (Real.log m1 - Real.log (1 - m1)) + α x * (Real.log m2 - Real.log (1 - m2)) := by
    rw [hcdef]; field_simp
  rw [← hc]
  obtain ⟨p1, p2⟩ := pos c
  obtain ⟨k1, k2⟩ := key c
  rw [Real.log_div p1.ne' hm1.1.ne', Real.log_div p2.ne' hm1'.ne', Real.log_div p1.ne' hm2.1.ne',
    Real.log_div p2.ne' hm2'.ne', k1, k2]
  have h1 : 0 < 1 + Real.exp c := by positivity
  field_simp
  ring

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ01 : ∀ x, 0 < μ x ∧ μ x < 1) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1) (hne : ∃ x, x ≠ xstar)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∃ u : Fin M → ℝ, (∀ x, x ≠ xstar → u x ∈ Icc (μ x) (μ xstar)) ∧
      (∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar),
        ENNReal.ofReal (α xstar) * rateE Fam xstar (u x) (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x (u x) (μ x) ≤
        ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) ∧
      ∑ x ∈ univ.erase xstar, rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = 1 := by
  have hμpos : ∀ x, 0 < μ x := fun x => (hμ01 x).1
  -- the explicit objective and minimiser
  set F : Fin M → ℝ → ℝ → ℝ → ℝ := fun w a t v =>
    a * (v * Real.log (v / μ xstar) + (1 - v) * Real.log ((1 - v) / (1 - μ xstar))) +
      t * (v * Real.log (v / μ w) + (1 - v) * Real.log ((1 - v) / (1 - μ w))) with hF
  set Lg : Fin M → ℝ → ℝ → ℝ := fun w a t =>
    (a * (Real.log (μ xstar) - Real.log (1 - μ xstar)) + t * (Real.log (μ w) - Real.log (1 - μ w))) /
      (a + t) with hLg
  set V : Fin M → ℝ → ℝ → ℝ := fun w a t =>
    Real.exp (Lg w a t) / (1 + Real.exp (Lg w a t)) with hV
  set G : (Fin M → ℝ) → Fin M → ℝ := fun γ w => F w (γ xstar) (γ w) (V w (γ xstar) (γ w)) with hG
  have hrate : ∀ x v θ, 0 < θ ∧ θ < 1 → 0 < v ∧ v < 1 →
      rateE Fam x v θ =
        ENNReal.ofReal (v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))) := by
    intro x v θ hθ hv
    unfold rateE
    rw [rateI_bernoulli Fam hFam x v θ hv hθ]
    exact EReal.real_coe_toENNReal _
  have hKnn : ∀ v θ, 0 < v ∧ v < 1 → 0 < θ ∧ θ < 1 →
      0 ≤ v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ)) := by
    intro v θ hv hθ
    rw [b9_K_eq]
    exact add_nonneg (b9_psi_nonneg _ _ hv.1 hθ.1)
      (b9_psi_nonneg _ _ (by linarith [hv.2]) (by linarith [hθ.2]))
  have hKpos : ∀ v θ, 0 < v ∧ v < 1 → 0 < θ ∧ θ < 1 → v ≠ θ →
      0 < v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ)) := by
    intro v θ hv hθ hne
    rw [b9_K_eq]
    exact add_pos_of_pos_of_nonneg (b9_psi_pos _ _ hv.1 hθ.1 hne)
      (b9_psi_nonneg _ _ (by linarith [hv.2]) (by linarith [hθ.2]))
  have hV01 : ∀ w a t, 0 < V w a t ∧ V w a t < 1 := fun w a t =>
    ⟨(b9_sig (Lg w a t)).1, (b9_sig (Lg w a t)).2.1⟩
  have hmin : ∀ w a t v, 0 < a → 0 < t → 0 < v ∧ v < 1 → F w a t (V w a t) ≤ F w a t v := by
    intro w a t v ha ht hv
    have hrel : (a + t) * (Real.log (V w a t) - Real.log (1 - V w a t)) =
        a * (Real.log (μ xstar) - Real.log (1 - μ xstar)) + t * (Real.log (μ w) - Real.log (1 - μ w)) := by
      rw [hV, (b9_sig _).2.2, hLg]; field_simp
    have := b9_min a t (μ xstar) (μ w) v (V w a t) ha ht (hμ01 _) (hμ01 _) hv (hV01 w a t) hrel
    simpa only [hF] using this
  have hVbt : ∀ w, w ≠ xstar → ∀ a t, 0 < a → 0 < t → μ w < V w a t ∧ V w a t < μ xstar := by
    intro w hw a t ha ht
    have hlt : Real.log (μ w) - Real.log (1 - μ w) < Real.log (μ xstar) - Real.log (1 - μ xstar) := by
      have h1 := Real.log_lt_log (hμ01 w).1 (hxstar w hw)
      have h2 := Real.log_lt_log (by linarith [(hμ01 xstar).2]) (show 1 - μ xstar < 1 - μ w by
        linarith [hxstar w hw])
      linarith
    have hat : 0 < a + t := by linarith
    constructor
    · apply b9_lt_sig _ _ (hμ01 w)
      simp only [hLg]; rw [lt_div_iff₀ hat]; nlinarith
    · apply b9_sig_lt _ _ (hμ01 xstar)
      simp only [hLg]; rw [div_lt_iff₀ hat]; nlinarith
  have hFnn : ∀ w a t v, 0 ≤ a → 0 ≤ t → 0 < v ∧ v < 1 → 0 ≤ F w a t v := by
    intro w a t v ha ht hv
    have h1 := hKnn v _ hv (hμ01 xstar)
    have h2 := hKnn v _ hv (hμ01 w)
    simp only [hF]; positivity
  have hval : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar → ∀ v ∈ Icc (μ w) (μ xstar),
      ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (F w (γ xstar) (γ w) v) := by
    intro γ hγ w hw v hv
    have hv0 : 0 < v ∧ v < 1 :=
      ⟨lt_of_lt_of_le (hμpos w) hv.1, lt_of_le_of_lt hv.2 (hμ01 xstar).2⟩
    have h1 := hKnn v _ hv0 (hμ01 xstar)
    have h2 := hKnn v _ hv0 (hμ01 w)
    have := hγ xstar; have := hγ w
    rw [hrate xstar v _ (hμ01 _) hv0, hrate w v _ (hμ01 _) hv0,
      ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hinf : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) = ENNReal.ofReal (G γ w) := by
    intro γ hγ w hw
    have hval : ∀ v ∈ Icc (μ w) (μ xstar),
        ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (F w (γ xstar) (γ w) v) := by
      intro v hv
      have hv0 : 0 < v ∧ v < 1 :=
        ⟨lt_of_lt_of_le (hμpos w) hv.1, lt_of_le_of_lt hv.2 (hμ01 xstar).2⟩
      have h1 := hKnn v _ hv0 (hμ01 xstar)
      have h2 := hKnn v _ hv0 (hμ01 w)
      have := hγ xstar; have := hγ w
      rw [hrate xstar v _ (hμ01 _) hv0, hrate w v _ (hμ01 _) hv0,
        ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    obtain ⟨b1, b2⟩ := hVbt w hw (γ xstar) (γ w) (hγ _) (hγ _)
    apply le_antisymm
    · refine le_trans (iInf₂_le (V w (γ xstar) (γ w)) ⟨b1.le, b2.le⟩) ?_
      rw [hval _ ⟨b1.le, b2.le⟩]
    · refine le_iInf₂ fun v hv => ?_
      rw [hval v hv]
      exact ENNReal.ofReal_le_ofReal (hmin w _ _ v (hγ _) (hγ _)
        ⟨lt_of_lt_of_le (hμpos w) hv.1, lt_of_le_of_lt hv.2 (hμ01 xstar).2⟩)
  obtain ⟨x1, hx1⟩ := hne
  have hopt' : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧
      ∀ x, x ≠ xstar → G β y ≤ G α x := by
    intro β hβ hβ1
    have hS : (univ.erase xstar).Nonempty := ⟨x1, mem_erase.2 ⟨hx1, mem_univ x1⟩⟩
    obtain ⟨x0, hx0S, hx0⟩ := exists_min_image (univ.erase xstar) (G α) hS
    have hx0n := ne_of_mem_erase hx0S
    obtain ⟨y, hy, hle⟩ := hopt β hβ hβ1 x0 hx0n
    refine ⟨y, hy, fun x hx => ?_⟩
    rw [hinf β hβ y hy, hinf α hα x0 hx0n] at hle
    have hG0 : 0 ≤ G α x0 := hFnn _ _ _ _ (hα _).le (hα _).le (hV01 _ _ _)
    exact ((ENNReal.ofReal_le_ofReal_iff hG0).1 hle).trans (hx0 x (mem_erase.2 ⟨hx, mem_univ x⟩))
  set u : Fin M → ℝ := fun x => V x (α xstar) (α x) with hu
  set Pp : Fin M → ℝ := fun x =>
    u x * Real.log (u x / μ xstar) + (1 - u x) * Real.log ((1 - u x) / (1 - μ xstar)) with hPp
  set Qq : Fin M → ℝ := fun x =>
    u x * Real.log (u x / μ x) + (1 - u x) * Real.log ((1 - u x) / (1 - μ x)) with hQq
  have hQ : ∀ x, x ≠ xstar → 0 < Qq x := by
    intro x hx
    obtain ⟨b1, _⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    exact hKpos _ _ (hV01 _ _ _) (hμ01 x) b1.ne'
  have hP : ∀ x, x ≠ xstar → 0 ≤ Pp x := fun x _ => hKnn _ _ (hV01 _ _ _) (hμ01 xstar)
  have hD : ∀ x, x ≠ xstar → HasFDerivAt (fun γ => G γ x)
      (Pp x • ContinuousLinearMap.proj xstar + Qq x • ContinuousLinearMap.proj x :
        (Fin M → ℝ) →L[ℝ] ℝ) α := fun x hx =>
    b13_fderiv xstar x hx (μ xstar) (μ x) (hμ01 _) (hμ01 _) α (hα _) (hα _)
  have hsum := optimal_total_balance_of_hasFDerivAt G xstar α hα hα1 Pp Qq hQ hD hopt'
  refine ⟨u, fun x hx => ?_, fun x hx v hv => ?_, ?_⟩
  · obtain ⟨b1, b2⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    exact ⟨b1.le, b2.le⟩
  · obtain ⟨b1, b2⟩ := hVbt x hx (α xstar) (α x) (hα _) (hα _)
    rw [hval α hα x hx _ ⟨b1.le, b2.le⟩, hval α hα x hx v hv]
    exact ENNReal.ofReal_le_ofReal (hmin x _ _ v (hα _) (hα _)
      ⟨lt_of_lt_of_le (hμpos x) hv.1, lt_of_le_of_lt hv.2 (hμ01 xstar).2⟩)
  · have hterm : ∀ x ∈ univ.erase xstar,
        rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = ENNReal.ofReal (Pp x / Qq x) := by
      intro x hx
      have hx' := ne_of_mem_erase hx
      obtain ⟨b1, _⟩ := hVbt x hx' (α xstar) (α x) (hα _) (hα _)
      rw [hrate xstar _ _ (hμ01 _) (hV01 _ _ _), hrate x _ _ (hμ01 _) (hV01 _ _ _),
        ENNReal.ofReal_div_of_pos (hQ x hx')]
    rw [sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
      (fun x hx => div_nonneg (hP x (ne_of_mem_erase hx)) (hQ x (ne_of_mem_erase hx)).le), hsum,
      ENNReal.ofReal_one]


