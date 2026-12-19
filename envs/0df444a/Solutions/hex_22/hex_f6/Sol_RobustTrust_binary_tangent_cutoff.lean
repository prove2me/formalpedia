-- Prove2me | solution 1 for RobustTrust.binary_tangent_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:47:11.353438+00:00
-- url     : https://prove2.me/submissions/3007773f-1c8f-4d9f-9365-b58700c48ee4

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
import Theorems.hex_46.hex_07.Thm_RobustTrust_bayes_optimal_exists
open MeasureTheory ProbabilityTheory Set
set_option linter.style.haveILetI false

namespace RobustTrust
namespace TAN

lemma bb1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (binBelief x).1 1 = x := by
  simp [binBelief, max_eq_right hx.1, min_eq_left hx.2, hx.1, hx.2]

lemma bb0 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (binBelief x).1 0 = 1 - x := by
  simp [binBelief, max_eq_right hx.1, min_eq_left hx.2, hx.1, hx.2]

lemma pp_eq (D : DecisionProblem (Fin 2)) (σ : PrivStrat D) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    privPayoff D σ (binBelief x) =
      payoffProfile D σ 0 + x * (payoffProfile D σ 1 - payoffProfile D σ 0) := by
  unfold privPayoff dot
  rw [Fin.sum_univ_two, bb0 hx, bb1 hx]; ring

section
variable (D : DecisionProblem (Fin 2)) (hD : D.IsAdmissible)
include hD

lemma U_ge (σ : PrivStrat D) (x : ℝ) : privPayoff D σ (binBelief x) ≤ binU D x := by
  obtain ⟨σ0, h0⟩ := bayes_optimal_exists D hD (binBelief x)
  exact le_ciSup (f := fun σ' : PrivStrat D => privPayoff D σ' (binBelief x))
    ⟨_, by rintro _ ⟨σ', rfl⟩; exact h0 σ'⟩ σ

lemma U_eq (σ : PrivStrat D) (x : ℝ) (h : IsBayesOptimal D (binBelief x) σ) :
    binU D x = privPayoff D σ (binBelief x) := by
  haveI : Nonempty (PrivStrat D) := ⟨σ⟩
  exact le_antisymm (ciSup_le h) (U_ge D hD σ x)

/-- At an interior belief the derivative of `U` is the slope of any Bayes-optimal profile. -/
lemma deriv_eq (hdiff : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (binU D) x) {c : ℝ}
    (hc : c ∈ Ioo (0:ℝ) 1) (σ : PrivStrat D) (h : IsBayesOptimal D (binBelief c) σ) :
    deriv (binU D) c = payoffProfile D σ 1 - payoffProfile D σ 0 := by
  set w0 := payoffProfile D σ 0
  set w1 := payoffProfile D σ 1
  have hg : HasDerivAt (fun x => binU D x - (w0 + x * (w1 - w0))) (deriv (binU D) c - (w1 - w0)) c := by
    have := ((hasDerivAt_id c).mul_const (w1 - w0)).const_add w0
    exact (hdiff c hc).hasDerivAt.sub (by simpa using this)
  have hmin : IsLocalMin (fun x => binU D x - (w0 + x * (w1 - w0))) c := by
    have hn : Icc (0:ℝ) 1 ∈ nhds c := Icc_mem_nhds hc.1 hc.2
    filter_upwards [hn] with x hx
    have h1 := U_ge D hD σ x
    rw [pp_eq D σ hx] at h1
    have h2 := U_eq D hD σ c h
    rw [pp_eq D σ (Ioo_subset_Icc_self hc)] at h2
    linarith
  have := hmin.hasDerivAt_eq_zero hg
  linarith

end

end TAN
end RobustTrust

open RobustTrust RobustTrust.TAN in
theorem solution (D : DecisionProblem (Fin 2)) (hD : D.IsAdmissible)
    (hC2 : ContDiffOn ℝ 2 (binU D) (Icc 0 1))
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < secondDeriv (binU D) x)
    (lo hi : ℝ) (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < 1) (σl σh : PrivStrat D)
    (hσl : IsBayesOptimal D (binBelief lo) σl) (hσh : IsBayesOptimal D (binBelief hi) σh)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x ≤ cutoffB (secondDeriv (binU D)) lo hi →
        privPayoff D σh (binBelief x) ≤ privPayoff D σl (binBelief x)) ∧
      (cutoffB (secondDeriv (binU D)) lo hi ≤ x →
        privPayoff D σl (binBelief x) ≤ privPayoff D σh (binBelief x)) := by
  set U := binU D
  set U' := derivWithin U (Icc 0 1)
  set V := secondDeriv U
  have hU'cd : ContDiffOn ℝ 1 U' (Icc 0 1) :=
    hC2.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hVc : ContinuousOn V (Icc 0 1) :=
    (hU'cd.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by norm_num)).continuousOn
  have hUd : ∀ y ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ U y := fun y hy =>
    (hC2.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds hy.1 hy.2)
  have hU'd : ∀ y ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ U' y := fun y hy =>
    (hU'cd.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds hy.1 hy.2)
  have hU'eq : ∀ y ∈ Ioo (0:ℝ) 1, U' y = deriv U y := fun y hy =>
    derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  have hVeq : ∀ y ∈ Ioo (0:ℝ) 1, V y = deriv U' y := fun y hy =>
    derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  have hsub : Icc lo hi ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hlo.le hhi.le
  have hsubo : Ioo lo hi ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hlo.le hhi.le
  have hloI : lo ∈ Ioo (0:ℝ) 1 := ⟨hlo, hlh.trans hhi⟩
  have hhiI : hi ∈ Ioo (0:ℝ) 1 := ⟨hlo.trans hlh, hhi⟩
  -- FTC
  have hVi : IntervalIntegrable V volume lo hi :=
    (hVc.mono (by rw [uIcc_of_le hlh.le]; exact hsub)).intervalIntegrable
  have hxVi : IntervalIntegrable (fun y => y * V y) volume lo hi :=
    ((continuousOn_id.mul hVc).mono (by rw [uIcc_of_le hlh.le]; exact hsub)).intervalIntegrable
  have F1 : ∫ y in lo..hi, V y = U' hi - U' lo := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlh.le
      (hU'cd.continuousOn.mono hsub) (fun y hy => ?_) hVi
    rw [hVeq y (hsubo hy)]; exact (hU'd y (hsubo hy)).hasDerivAt
  have F2 : ∫ y in lo..hi, y * V y = (hi * U' hi - U hi) - (lo * U' lo - U lo) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y => y * U' y - U y)
      hlh.le (((continuousOn_id.mul hU'cd.continuousOn).sub
        (hC2.continuousOn)).mono hsub) (fun y hy => ?_) hxVi
    have h1 : HasDerivAt (fun y => y * U' y - U y) (1 * U' y + y * deriv U' y - deriv U y) y :=
      ((hasDerivAt_id' y).mul (hU'd y (hsubo hy)).hasDerivAt).sub (hUd y (hsubo hy)).hasDerivAt
    have e : y * V y = 1 * U' y + y * deriv U' y - deriv U y := by
      rw [hVeq y (hsubo hy), hU'eq y (hsubo hy)]; ring
    rw [e]; exact h1
  have hDn : 0 < ∫ y in lo..hi, V y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hVi (fun y hy => hpos y (hsubo hy)) hlh
  have hb : cutoffB V lo hi * (∫ y in lo..hi, V y) = ∫ y in lo..hi, y * V y := by
    rw [show cutoffB V lo hi = (∫ y in lo..hi, y * V y) / (∫ y in lo..hi, V y) from if_pos hlh]
    field_simp
  -- slopes
  have sl := deriv_eq D hD hUd hloI σl hσl
  have sh := deriv_eq D hD hUd hhiI σh hσh
  have ul := U_eq D hD σl lo hσl
  have uh := U_eq D hD σh hi hσh
  rw [pp_eq D σl (Ioo_subset_Icc_self hloI)] at ul
  rw [pp_eq D σh (Ioo_subset_Icc_self hhiI)] at uh
  rw [← hU'eq lo hloI] at sl
  rw [← hU'eq hi hhiI] at sh
  rw [pp_eq D σl hx, pp_eq D σh hx]
  rw [F1] at hb hDn
  rw [F2] at hb
  set b := cutoffB V lo hi
  have key : (payoffProfile D σh 0 + x * (payoffProfile D σh 1 - payoffProfile D σh 0)) -
      (payoffProfile D σl 0 + x * (payoffProfile D σl 1 - payoffProfile D σl 0)) =
      (x - b) * (U' hi - U' lo) := by
    rw [← sl, ← sh] at *
    nlinarith
  constructor
  · intro hxb
    have : (x - b) * (U' hi - U' lo) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hDn.le
    linarith
  · intro hxb
    have : 0 ≤ (x - b) * (U' hi - U' lo) := mul_nonneg (by linarith) hDn.le
    linarith

