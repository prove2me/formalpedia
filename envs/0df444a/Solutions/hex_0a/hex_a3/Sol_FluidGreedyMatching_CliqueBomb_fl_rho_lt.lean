-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_rho_lt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:02:27.190516+00:00
-- url     : https://prove2.me/submissions/581e1c36-8a4e-4f64-bc91-3f6508394a8f

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FLHelp_rho
open FluidGreedyMatching.CliqueBomb Real

lemma arctan_le_poly (y : ℝ) (hy : 0 ≤ y) : Real.arctan y ≤ y - y ^ 3 / 3 + y ^ 5 / 5 := by
  let g : ℝ → ℝ := fun y => y - y ^ 3 / 3 + y ^ 5 / 5 - Real.arctan y
  have hd : ∀ y, HasDerivAt g (y ^ 6 / (1 + y ^ 2)) y := by
    intro y
    have := (((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 3)).add
      ((hasDerivAt_pow 5 y).div_const 5)).sub (Real.hasDerivAt_arctan y)
    refine this.congr_deriv ?_
    have : (1 + y ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; positivity)
  have := hmono hy
  simp only [g] at this
  simp at this
  linarith

lemma poly_le_arctan (y : ℝ) (hy : 0 ≤ y) :
    y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 ≤ Real.arctan y := by
  let g : ℝ → ℝ := fun y => Real.arctan y - (y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7)
  have hd : ∀ y, HasDerivAt g (y ^ 8 / (1 + y ^ 2)) y := by
    intro y
    have := (Real.hasDerivAt_arctan y).sub ((((hasDerivAt_id' y).sub
      ((hasDerivAt_pow 3 y).div_const 3)).add ((hasDerivAt_pow 5 y).div_const 5)).sub
      ((hasDerivAt_pow 7 y).div_const 7))
    refine this.congr_deriv ?_
    have : (1 + y ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; positivity)
  have := hmono hy
  simp only [g] at this
  simp at this
  linarith

/-- ψ₁ := (π/2 - θ(1))/√3 lies in [a,b]. -/
lemma psi1_bounds :
    (1 : ℝ) / 5 - 1 / 125 + 9 / 15625 - 27 / 546875 ≤ (Real.pi / 2 - theta 1) / Real.sqrt 3 ∧
    (Real.pi / 2 - theta 1) / Real.sqrt 3 ≤ (1 : ℝ) / 5 - 1 / 125 + 9 / 15625 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hθ : Real.pi / 2 - theta 1 = Real.arctan (Real.sqrt 3 / 5) := by
    unfold theta
    have : Real.sqrt 3 / 5 = ((2 * 1 + 3) / Real.sqrt 3)⁻¹ := by
      field_simp; norm_num
    rw [this, Real.arctan_inv_of_pos (by positivity)]
  rw [hθ]
  set y := Real.sqrt 3 / 5 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = 3 / 25 := by rw [hy]; field_simp; rw [h3s]; norm_num
  have hyd : y / Real.sqrt 3 = 1 / 5 := by rw [hy]; field_simp
  have e1 : y - y ^ 3 / 3 + y ^ 5 / 5 = y * (1 - y ^ 2 / 3 + (y ^ 2) ^ 2 / 5) := by ring
  have e2 : y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 =
      y * (1 - y ^ 2 / 3 + (y ^ 2) ^ 2 / 5 - (y ^ 2) ^ 3 / 7) := by ring
  have u := arctan_le_poly y hy0
  have l := poly_le_arctan y hy0
  rw [e1, hy2] at u
  rw [e2, hy2] at l
  constructor
  · rw [le_div_iff₀ h3]
    have : y = Real.sqrt 3 / 5 := hy
    rw [this] at l
    nlinarith
  · rw [div_le_iff₀ h3]
    have : y = Real.sqrt 3 / 5 := hy
    rw [this] at u
    nlinarith

lemma sqrt7_bounds : (26457513 : ℝ) / 10 ^ 7 ≤ Real.sqrt 7 ∧ Real.sqrt 7 ≤ 26457514 / 10 ^ 7 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma x_bounds :
    (45820777 : ℝ) / 10 ^ 8 ≤ terminalSatellite ∧ terminalSatellite ≤ 45823242 / 10 ^ 8 := by
  obtain ⟨pl, pu⟩ := psi1_bounds
  obtain ⟨sl, su⟩ := sqrt7_bounds
  set ψ := (Real.pi / 2 - theta 1) / Real.sqrt 3 with hψ
  have ht : terminalSatellite = Real.exp ψ / Real.sqrt 7 := by
    unfold terminalSatellite; rw [hψ]; ring
  set a : ℝ := 1 / 5 - 1 / 125 + 9 / 15625 - 27 / 546875 with ha
  set b : ℝ := 1 / 5 - 1 / 125 + 9 / 15625 with hb
  have hea : |Real.exp a - ∑ m ∈ Finset.range 5, a ^ m / m.factorial| ≤
      |a| ^ 5 * ((Nat.succ 5 : ℝ) / (Nat.factorial 5 * 5)) :=
    Real.exp_bound (by rw [ha]; norm_num [abs_of_pos]) (by norm_num)
  have heb : |Real.exp b - ∑ m ∈ Finset.range 5, b ^ m / m.factorial| ≤
      |b| ^ 5 * ((Nat.succ 5 : ℝ) / (Nat.factorial 5 * 5)) :=
    Real.exp_bound (by rw [hb]; norm_num [abs_of_pos]) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hea heb
  rw [ha] at hea; rw [hb] at heb
  norm_num [abs_of_pos] at hea heb
  have hlo := (abs_le.1 hea).1
  have hhi := (abs_le.1 heb).2
  have e1 : Real.exp a ≤ Real.exp ψ := Real.exp_le_exp.2 pl
  have e2 : Real.exp ψ ≤ Real.exp b := Real.exp_le_exp.2 pu
  rw [ha] at e1; rw [hb] at e2
  have h7 : 0 < Real.sqrt 7 := by positivity
  rw [ht]
  constructor
  · rw [le_div_iff₀ h7]; nlinarith
  · rw [div_le_iff₀ h7]; nlinarith


noncomputable def Ef (r : ℝ) : ℝ := Real.exp ((theta r - theta 1) / Real.sqrt 3)

noncomputable def Ap (r : ℝ) : ℝ :=
  9911 / 20000 * r ^ 7 + 25223 / 50000 * r ^ 6 + 5021 / 20000 * r ^ 5 - 28541 / 100000 * r ^ 4
    + 5971 / 25000 * r ^ 3 - 3443 / 25000 * r ^ 2 + 603 / 12500 * r - 153 / 20000

noncomputable def Ad (r : ℝ) : ℝ :=
  7 * (9911 / 20000) * r ^ 6 + 6 * (25223 / 50000) * r ^ 5 + 5 * (5021 / 20000) * r ^ 4
    - 4 * (28541 / 100000) * r ^ 3 + 3 * (5971 / 25000) * r ^ 2 - 2 * (3443 / 25000) * r
    + 603 / 12500

noncomputable def Ph (t : ℝ) : ℝ :=
  9911 / 20000 + 25223 / 50000 * t + 5021 / 20000 * t ^ 2 - 28541 / 100000 * t ^ 3
    + 5971 / 25000 * t ^ 4 - 3443 / 25000 * t ^ 5 + 603 / 12500 * t ^ 6 - 153 / 20000 * t ^ 7

noncomputable def Np (r : ℝ) : ℝ := -(r * (r + 2) * Ap r + gamma r * (r * Ad r - 8 * Ap r))

noncomputable def Wf (r : ℝ) : ℝ :=
  -(2 / Real.sqrt 7) * Ef r * Real.sqrt (gamma r) * Ap r / r ^ 8

noncomputable def Wd (r : ℝ) : ℝ :=
  2 / Real.sqrt 7 * Ef r * Np r / (Real.sqrt (gamma r) * r ^ 9)

lemma gamma_pos (r : ℝ) : 0 < gamma r := by unfold gamma; nlinarith [sq_nonneg (r + 3 / 2)]

lemma hasDerivAt_gamma (r : ℝ) : HasDerivAt gamma (2 * r + 3) r := by
  have := ((hasDerivAt_pow 2 r).add ((hasDerivAt_id' r).const_mul 3)).add_const 3
  refine this.congr_deriv ?_
  simp

lemma hasDerivAt_theta (r : ℝ) : HasDerivAt theta (Real.sqrt 3 / (2 * gamma r)) r := by
  have h := ((((hasDerivAt_id' r).const_mul 2).add_const 3).div_const (Real.sqrt 3)).arctan
  refine h.congr_deriv ?_
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hg := gamma_pos r
  have e1 : ((2 * r + 3) / Real.sqrt 3) ^ 2 = (2 * r + 3) ^ 2 / 3 := by rw [div_pow, h3s]
  have e2 : 2 * 1 / Real.sqrt 3 = 2 * Real.sqrt 3 / 3 := by
    field_simp; rw [h3s]
  rw [e1, e2]
  unfold gamma at hg ⊢
  have hg' : 3 + (2 * r + 3) ^ 2 ≠ 0 := by positivity
  have hg2 : r ^ 2 + 3 * r + 3 ≠ 0 := hg.ne'
  have e3 : (1 : ℝ) + (2 * r + 3) ^ 2 / 3 = 4 * (r ^ 2 + 3 * r + 3) / 3 := by ring
  rw [e3, one_div_div]
  field_simp
  ring

lemma hasDerivAt_Ef (r : ℝ) : HasDerivAt Ef (Ef r / (2 * gamma r)) r := by
  have h := (((hasDerivAt_theta r).sub_const (theta 1)).div_const (Real.sqrt 3)).exp
  refine h.congr_deriv ?_
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hg := (gamma_pos r).ne'
  unfold Ef
  field_simp

lemma hasDerivAt_Ap (r : ℝ) : HasDerivAt Ap (Ad r) r := by
  unfold Ap Ad
  have := ((((((((hasDerivAt_pow 7 r).const_mul (9911 / 20000 : ℝ)).add
    ((hasDerivAt_pow 6 r).const_mul (25223 / 50000 : ℝ))).add
    ((hasDerivAt_pow 5 r).const_mul (5021 / 20000 : ℝ))).sub
    ((hasDerivAt_pow 4 r).const_mul (28541 / 100000 : ℝ))).add
    ((hasDerivAt_pow 3 r).const_mul (5971 / 25000 : ℝ))).sub
    ((hasDerivAt_pow 2 r).const_mul (3443 / 25000 : ℝ))).add
    ((hasDerivAt_id' r).const_mul (603 / 12500 : ℝ))).sub_const (153 / 20000 : ℝ)
  refine this.congr_deriv ?_
  simp; ring

lemma hasDerivAt_Wf (r : ℝ) (hr : 0 < r) : HasDerivAt Wf (Wd r) r := by
  have hg := gamma_pos r
  have hs := ((hasDerivAt_gamma r).sqrt hg.ne')
  have h := (((((hasDerivAt_Ef r).const_mul (-(2 / Real.sqrt 7))).mul hs).mul
    (hasDerivAt_Ap r)).div (hasDerivAt_pow 8 r) (pow_ne_zero 8 hr.ne'))
  refine h.congr_deriv ?_
  unfold Wd Np
  set s := Real.sqrt (gamma r) with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 hg
  have hss : gamma r = s ^ 2 := (Real.sq_sqrt hg.le).symm
  rw [hss]
  have h7 : Real.sqrt 7 ≠ 0 := by positivity
  have hr0 : r ≠ 0 := hr.ne'
  norm_num
  field_simp
  ring

lemma R_nonneg (r : ℝ) (hr : 1 ≤ r) : 0 ≤ Np r - (r + 2) ^ 2 * r ^ 6 := by
  obtain ⟨v, rfl⟩ : ∃ v : ℝ, r = 1 + v ^ 2 :=
    ⟨Real.sqrt (r - 1), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  have hpos : 0 < (1 + v ^ 2) ^ 4 := by positivity
  have key : (1 + v ^ 2) ^ 4 * (Np (1 + v ^ 2) - (1 + v ^ 2 + 2) ^ 2 * (1 + v ^ 2) ^ 6) =
      3 / 10000 + 7 / 3125 * v ^ 2 + 397 / 50000 * (v ^ 2) ^ 2 + 4539 / 100000 * (v ^ 2) ^ 3
      + 253 / 3125 * (v ^ 2) ^ 4 + 213 / 6250 * (v ^ 2) ^ 5 + 623 / 20000 * (v ^ 2) ^ 6
      + 227 / 2000 * (v ^ 2) ^ 7 + 8469 / 100000 * (v ^ 2) ^ 8 + 13 / 3125 * (v ^ 2) ^ 9
      + 103 / 100000 * (v ^ 2) ^ 10 + 671 / 100000 * (v ^ 2) ^ 11
      + 1 / 100000 * (v ^ 2) ^ 12 := by
    unfold Np Ap Ad gamma; ring
  have : 0 ≤ (1 + v ^ 2) ^ 4 * (Np (1 + v ^ 2) - (1 + v ^ 2 + 2) ^ 2 * (1 + v ^ 2) ^ 6) := by
    rw [key]; positivity
  exact (mul_nonneg_iff_of_pos_left hpos).1 this

lemma Ef_pos (r : ℝ) : 0 < Ef r := Real.exp_pos _

lemma f_eq (r : ℝ) (hr : 0 < r) : exactIntegrand r =
    2 / Real.sqrt 7 * Ef r * ((r + 2) ^ 2 * r ^ 6) / (Real.sqrt (gamma r) * r ^ 9) := by
  have hg := gamma_pos r
  unfold exactIntegrand hubAsRatio
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 7)]
  set s := Real.sqrt (gamma r) with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 hg
  have hss : gamma r = s ^ 2 := (Real.sq_sqrt hg.le).symm
  rw [hss]
  have h7 : Real.sqrt 7 ≠ 0 := by positivity
  unfold Ef
  field_simp

lemma f_le (r : ℝ) (hr : 1 ≤ r) : exactIntegrand r ≤ Wd r := by
  have hr0 : 0 < r := by linarith
  rw [f_eq r hr0]
  unfold Wd
  have hR := R_nonneg r hr
  have hc : 0 ≤ 2 / Real.sqrt 7 * Ef r / (Real.sqrt (gamma r) * r ^ 9) := by
    have := Ef_pos r; positivity
  have : 2 / Real.sqrt 7 * Ef r * Np r / (Real.sqrt (gamma r) * r ^ 9) -
      2 / Real.sqrt 7 * Ef r * ((r + 2) ^ 2 * r ^ 6) / (Real.sqrt (gamma r) * r ^ 9) =
      2 / Real.sqrt 7 * Ef r / (Real.sqrt (gamma r) * r ^ 9) *
        (Np r - (r + 2) ^ 2 * r ^ 6) := by ring
  nlinarith [mul_nonneg hc hR]

lemma f_nonneg (r : ℝ) (hr : 0 < r) : 0 ≤ exactIntegrand r := by
  rw [f_eq r hr]; have := Ef_pos r; have := gamma_pos r; positivity


lemma Wf_eq (r : ℝ) (hr : 0 < r) : Wf r =
    -(2 / Real.sqrt 7) * Ef r * Real.sqrt (1 + 3 * r⁻¹ + 3 * r⁻¹ ^ 2) * Ph r⁻¹ := by
  have hg : gamma r = r ^ 2 * (1 + 3 * r⁻¹ + 3 * r⁻¹ ^ 2) := by
    unfold gamma; field_simp
  have hsq : Real.sqrt (gamma r) = r * Real.sqrt (1 + 3 * r⁻¹ + 3 * r⁻¹ ^ 2) := by
    rw [hg, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  unfold Wf
  rw [hsq]
  unfold Ap Ph
  field_simp

lemma Ef_tendsto : Tendsto Ef atTop (𝓝 (Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3))) := by
  have h1 : Tendsto (fun r : ℝ => (2 * r + 3) / Real.sqrt 3) atTop atTop := by
    apply Tendsto.atTop_div_const (by positivity)
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by norm_num))
  have h2 : Tendsto theta atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  have h3 : Continuous (fun x : ℝ => Real.exp ((x - theta 1) / Real.sqrt 3)) := by fun_prop
  exact (h3.tendsto _).comp h2

lemma Wf_tendsto : Tendsto Wf atTop
    (𝓝 (-(2 / Real.sqrt 7) * Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) * 1 * Ph 0)) := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hS : Tendsto (fun r : ℝ => Real.sqrt (1 + 3 * r⁻¹ + 3 * r⁻¹ ^ 2)) atTop (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => Real.sqrt (1 + 3 * t + 3 * t ^ 2)) := by fun_prop
    have := (hc.tendsto 0).comp hinv
    simp only [mul_zero, add_zero, zero_pow two_ne_zero, Real.sqrt_one] at this
    exact this
  have hP : Tendsto (fun r : ℝ => Ph r⁻¹) atTop (𝓝 (Ph 0)) := by
    have hc : Continuous Ph := by unfold Ph; fun_prop
    exact (hc.tendsto 0).comp hinv
  have hlim := ((Ef_tendsto.const_mul (-(2 / Real.sqrt 7))).mul hS).mul hP
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Wf_eq r hr]

lemma Wf_one : Wf 1 = -2 * (6921 / 6250) := by
  unfold Wf Ef Ap gamma
  simp only [sub_self, zero_div, Real.exp_zero]
  have h7 : Real.sqrt 7 ≠ 0 := by positivity
  norm_num

lemma integral_bound :
    ∫ x in Set.Ici (1 : ℝ), exactIntegrand x ≤
      -(2 / Real.sqrt 7) * Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) * 1 * Ph 0 - Wf 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt Wf (Wd x) x := fun x hx =>
    hasDerivAt_Wf x (by have : (1 : ℝ) ≤ x := hx; linarith)
  have hpos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ Wd x := fun x hx => by
    have : (1 : ℝ) < x := hx
    exact (f_nonneg x (by linarith)).trans (f_le x this.le)
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos Wf_tendsto
  have hW := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos Wf_tendsto
  rw [← hI]
  by_cases hf : IntegrableOn exactIntegrand (Set.Ioi 1)
  · exact setIntegral_mono_on hf hW measurableSet_Ioi (fun x hx => f_le x (le_of_lt hx))
  · rw [integral_undef hf]
    exact setIntegral_nonneg measurableSet_Ioi hpos

end FLHelp_rho

open FluidGreedyMatching.CliqueBomb FLHelp_rho in
theorem solution : FluidGreedyMatching.CliqueBomb.rho < (6569 : ℝ) / 10000 := by
  have hI := integral_bound
  rw [Wf_one] at hI
  obtain ⟨xl, xu⟩ := x_bounds
  have hx : terminalSatellite = (Real.sqrt 7)⁻¹ *
      Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) := rfl
  have hlim : -(2 / Real.sqrt 7) * Real.exp ((Real.pi / 2 - theta 1) / Real.sqrt 3) * 1 * Ph 0 =
      -2 * (9911 / 20000) * terminalSatellite := by
    rw [hx]; unfold Ph; ring
  rw [hlim] at hI
  unfold rho
  nlinarith
