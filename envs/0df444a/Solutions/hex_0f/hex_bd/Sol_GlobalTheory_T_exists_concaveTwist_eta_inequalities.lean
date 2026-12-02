-- Prove2me | solution 1 for GlobalTheory.T.exists_concaveTwist_eta_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:04:28.979197+00:00
-- url     : https://prove2.me/submissions/05ac76a0-06c5-4efd-8b39-85085e7d0f8c

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 800000

private noncomputable abbrev vfun (T y : ℝ) : ℝ :=
  y + Real.log (1 + Real.exp (-T)) - Real.log (1 + Real.exp (y - T))
private noncomputable abbrev etafun (T y : ℝ) : ℝ :=
  2 + vfun T y + Real.log (1 + vfun T y)
private noncomputable abbrev pfun (T y : ℝ) : ℝ := (1 + Real.exp (y-T))⁻¹
private noncomputable abbrev eta1fun (T y : ℝ) : ℝ :=
  pfun T y * (1 + (1 + vfun T y)⁻¹)
private noncomputable abbrev eta2fun (T y : ℝ) : ℝ :=
  -(pfun T y * (1 - pfun T y)) * (1 + (1 + vfun T y)⁻¹) -
    pfun T y * (pfun T y * ((1 + vfun T y)^2)⁻¹)

private theorem v_ge_self (T y : ℝ) (hy : y ≤ 0) : y ≤ vfun T y := by
  have he : Real.exp (y - T) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)
  have hl := Real.log_le_log (by positivity : 0 < 1 + Real.exp (y - T))
    (add_le_add (le_refl 1) he)
  dsimp [vfun]
  linarith

private theorem v_le_self (T y : ℝ) (hy : 0 ≤ y) : vfun T y ≤ y := by
  have he : Real.exp (-T) ≤ Real.exp (y - T) := Real.exp_le_exp.mpr (by linarith)
  have hl := Real.log_le_log (by positivity : 0 < 1 + Real.exp (-T))
    (add_le_add (le_refl 1) he)
  dsimp [vfun]
  linarith

private theorem v_nonneg (T y : ℝ) (hy : 0 ≤ y) : 0 ≤ vfun T y := by
  have he : 1 ≤ Real.exp y := Real.one_le_exp_iff.mpr hy
  have hm : Real.exp (y-T) = Real.exp y * Real.exp (-T) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hab : 1 + Real.exp (y-T) ≤ Real.exp y * (1 + Real.exp (-T)) := by
    rw [hm]
    nlinarith
  have hl := Real.log_le_log (by positivity : 0 < 1 + Real.exp (y-T)) hab
  rw [Real.log_mul (Real.exp_pos y).ne' (by positivity), Real.log_exp] at hl
  dsimp [vfun]
  linarith

private theorem v_gt (T y : ℝ) (hy : -(1:ℝ)/4 < y) : -(1:ℝ)/4 < vfun T y := by
  by_cases h : y ≤ 0
  · exact hy.trans_le (v_ge_self T y h)
  · exact lt_of_lt_of_le (by norm_num) (v_nonneg T y (le_of_not_ge h))

private theorem eta_pos (T y : ℝ) (hy : -(1:ℝ)/4 < y) : 0 < etafun T y := by
  have hv := v_gt T y hy
  have hx : 0 < 1 + vfun T y := by linarith
  have hi : (1 + vfun T y)⁻¹ ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2)
      (show (1:ℝ)/2 ≤ 1 + vfun T y by linarith)
    norm_num [one_div] at h ⊢
    exact h
  have hl := Real.one_sub_inv_le_log_of_pos hx
  change 0 < 2 + vfun T y + Real.log (1 + vfun T y)
  linarith

private theorem v_smooth (T : ℝ) : ContDiff ℝ ∞ (vfun T) := by
  apply ContDiff.sub
  · exact contDiff_id.add contDiff_const
  · apply ContDiff.log
    · exact contDiff_const.add ((contDiff_id.sub contDiff_const).exp)
    · intro x
      positivity

private theorem eta_smooth (T : ℝ) :
    ContDiffOn ℝ ∞ (etafun T) (Set.Ioi (-(1:ℝ)/4)) := by
  apply ContDiffOn.add
  · exact contDiffOn_const.add (v_smooth T).contDiffOn
  · apply ContDiffOn.log
    · exact contDiffOn_const.add (v_smooth T).contDiffOn
    · intro y hy
      have hv := v_gt T y hy
      linarith

private theorem v_upper (T y : ℝ) (hT : 0 ≤ T) : vfun T y ≤ T + 1 := by
  have he : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-T))
  have hl := Real.log_le_log (Real.exp_pos (y-T))
    (show Real.exp (y-T) ≤ 1 + Real.exp (y-T) by linarith)
  rw [Real.log_exp] at hl
  dsimp [vfun]
  linarith

private theorem algebra_bounds (v p : ℝ) (hv : 0 ≤ v) (hp0 : 0 < p) (hp1 : p < 1) :
    let a := 2 + v + Real.log (1 + v)
    let b := p * (1 + (1 + v)⁻¹)
    let c := -(p * (1-p)) * (1 + (1+v)⁻¹) - p * (p * ((1+v)^2)⁻¹)
    0 ≤ b ∧ b ≤ 2 ∧ 2 ≤ a ∧ c < 0 ∧ a ≤ 2 + 2*v ∧
      a + b^2 / (-c) ≤ 8 * (1 + v^2) := by
  dsimp only
  have hx : 0 < 1 + v := by linarith
  have hxi : 0 < (1+v)⁻¹ := inv_pos.mpr hx
  have hxi1 : (1+v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hb0 : 0 ≤ p * (1 + (1+v)⁻¹) := by positivity
  have hb1 : p * (1 + (1+v)⁻¹) ≤ 2 := by
    calc
      p * (1 + (1+v)⁻¹) ≤ 1 * (1 + (1+v)⁻¹) :=
        mul_le_mul_of_nonneg_right hp1.le (by positivity)
      _ ≤ 2 := by linarith
  have hl0 := Real.log_nonneg (show 1 ≤ 1+v by linarith)
  have hl1 := Real.log_le_sub_one_of_pos hx
  have hfirst : 0 < p * (1-p) * (1+(1+v)⁻¹) := by positivity
  have hlast : 0 < p * (p * ((1+v)^2)⁻¹) := by positivity
  have hc : -(p*(1-p)) * (1+(1+v)⁻¹) - p*(p*((1+v)^2)⁻¹) < 0 := by
    nlinarith
  have hd : 0 < -(-(p*(1-p)) * (1+(1+v)⁻¹) - p*(p*((1+v)^2)⁻¹)) := by
    linarith
  have hnum : (p * (1+(1+v)⁻¹))^2 =
      (v+2)^2 * (p*(p*((1+v)^2)⁻¹)) := by
    field_simp [ne_of_gt hx]
    <;> ring
  have hmul := mul_nonneg (sq_nonneg (v+2)) hfirst.le
  have hratio : (p*(1+(1+v)⁻¹))^2 /
      (-(-(p*(1-p))*(1+(1+v)⁻¹)-p*(p*((1+v)^2)⁻¹))) ≤ (v+2)^2 := by
    apply (div_le_iff₀ hd).mpr
    rw [hnum]
    nlinarith
  refine ⟨hb0, hb1, ?_, hc, ?_, ?_⟩
  · linarith
  · linarith
  · nlinarith [sq_nonneg (7*v-3)]

private theorem eta_bounds (T y : ℝ) (hT : 0 ≤ T) (hy : 0 ≤ y) :
    0 ≤ eta1fun T y ∧ eta1fun T y ≤ 2 ∧ 2 ≤ etafun T y ∧ eta2fun T y < 0 ∧
    etafun T y ≤ 2 + 2 * min y (T+1) ∧
    etafun T y + eta1fun T y^2 / (-eta2fun T y) ≤ 8 * (1+(min y (T+1))^2) := by
  have hv0 := v_nonneg T y hy
  have hvy := v_le_self T y hy
  have hvT := v_upper T y hT
  have hm : vfun T y ≤ min y (T+1) := le_min hvy hvT
  have hp0 : 0 < pfun T y := by dsimp [pfun]; positivity
  have hp1 : pfun T y < 1 := by
    apply inv_lt_one_of_one_lt₀
    linarith [Real.exp_pos (y-T)]
  have h := algebra_bounds (vfun T y) (pfun T y) hv0 hp0 hp1
  change 0 ≤ eta1fun T y ∧ eta1fun T y ≤ 2 ∧ 2 ≤ etafun T y ∧ eta2fun T y < 0 ∧
    etafun T y ≤ 2 + 2*vfun T y ∧
    etafun T y + eta1fun T y^2 / (-eta2fun T y) ≤ 8 * (1+(vfun T y)^2) at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
  · linarith [h.2.2.2.2.1]
  · have hs : (vfun T y)^2 ≤ (min y (T+1))^2 := by nlinarith
    linarith [h.2.2.2.2.2]

private theorem eta_mid (T y : ℝ) (hT : 2 ≤ T) (h1 : T-1 ≤ y) (h2 : y ≤ T+1) :
    3 / 16 ≤ -eta2fun T y ∧ T ≤ etafun T y := by
  have hy : 0 ≤ y := by linarith
  have hv0 := v_nonneg T y hy
  have hden : 0 < 1+Real.exp (y-T) := by positivity
  have heup : Real.exp (y-T) ≤ 3 :=
    (Real.exp_le_exp.mpr (show y-T ≤ 1 by linarith)).trans Real.exp_one_lt_three.le
  have helow : (1:ℝ)/3 ≤ Real.exp (y-T) := by
    have hi := one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
    have he := Real.exp_le_exp.mpr (show -(1:ℝ) ≤ y-T by linarith)
    rw [Real.exp_neg] at he
    simp only [one_div] at hi
    simpa only [one_div] using hi.trans he
  have hp4 : (1:ℝ)/4 ≤ pfun T y := by
    have h := one_div_le_one_div_of_le hden (show 1+Real.exp (y-T) ≤ 4 by linarith)
    simpa only [pfun, one_div] using h
  have hp34 : pfun T y ≤ (3:ℝ)/4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4/3)
      (show (4:ℝ)/3 ≤ 1+Real.exp (y-T) by linarith)
    norm_num [one_div] at h
    exact h
  have hpp : (3:ℝ)/16 ≤ pfun T y * (1-pfun T y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp4) (sub_nonneg.mpr hp34)]
  have hxi : 0 ≤ (1+vfun T y)⁻¹ := by positivity
  have hnon := mul_nonneg (show 0 ≤ pfun T y*(1-pfun T y) by linarith) hxi
  have hlast : 0 ≤ pfun T y*(pfun T y*((1+vfun T y)^2)⁻¹) := by positivity
  constructor
  · change (3:ℝ)/16 ≤ -(-(pfun T y*(1-pfun T y))*(1+(1+vfun T y)⁻¹)-
        pfun T y*(pfun T y*((1+vfun T y)^2)⁻¹))
    nlinarith
  · have hexflip : 1 + Real.exp (y-T) = Real.exp (y-T)*(1+Real.exp (T-y)) := by
      have hp : Real.exp (y-T)*Real.exp (T-y) = 1 := by
        rw [← Real.exp_add]
        convert Real.exp_zero using 1 <;> ring
      nlinarith
    have hlflip : Real.log (1+Real.exp (y-T)) =
        y-T+Real.log (1+Real.exp (T-y)) := by
      rw [hexflip, Real.log_mul (Real.exp_pos (y-T)).ne' (by positivity), Real.log_exp]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      convert Real.exp_add 1 1 using 1 <;> norm_num
    have he1 := Real.exp_one_gt_two.le
    have hep : 1+Real.exp 1 ≤ Real.exp 2 := by rw [he2]; nlinarith
    have hem : Real.exp (T-y) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have hl2 := Real.log_le_log (by positivity : 0 < 1+Real.exp (T-y))
      ((add_le_add (le_refl 1) hem).trans hep)
    rw [Real.log_exp] at hl2
    have hs0 := Real.log_nonneg (show 1 ≤ 1+Real.exp (-T) by linarith [Real.exp_pos (-T)])
    have hvlow : T-2 ≤ vfun T y := by
      dsimp [vfun]
      rw [hlflip]
      linarith
    have hl0 := Real.log_nonneg (show 1 ≤ 1+vfun T y by linarith)
    change T ≤ 2+vfun T y+Real.log (1+vfun T y)
    linarith

private theorem v_deriv (T y : ℝ) : HasDerivAt (vfun T) (pfun T y) y := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (x-T)) (Real.exp (y-T)) y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).sub_const T).exp
  have hl := (he.const_add 1).log (by positivity : 1+Real.exp (y-T) ≠ 0)
  have hd := ((hasDerivAt_id' y).add_const (Real.log (1+Real.exp (-T)))).sub hl
  convert hd using 1 <;> try rfl
  all_goals
    try dsimp [vfun, pfun]
    field_simp [ne_of_gt (show 0 < 1+Real.exp (y-T) by positivity)]
    <;> ring

private theorem p_deriv (T y : ℝ) :
    HasDerivAt (pfun T) (-(pfun T y * (1-pfun T y))) y := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (x-T)) (Real.exp (y-T)) y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).sub_const T).exp
  have hd := (he.const_add 1).inv (by positivity : 1+Real.exp (y-T) ≠ 0)
  convert hd using 1 <;> try rfl
  all_goals
    try dsimp [vfun, pfun]
    field_simp [ne_of_gt (show 0 < 1+Real.exp (y-T) by positivity)]
    <;> ring

private theorem eta_deriv (T y : ℝ) (hy : -(1:ℝ)/4 < y) :
    HasDerivAt (etafun T) (eta1fun T y) y := by
  have hv := v_deriv T y
  have hx : 1+vfun T y ≠ 0 := by have h := v_gt T y hy; linarith
  have hd := (hv.const_add 2).add ((hv.const_add 1).log hx)
  convert hd using 1 <;> try rfl
  all_goals
    try dsimp [etafun, eta1fun]
    ring

private theorem eta1_deriv (T y : ℝ) (hy : -(1:ℝ)/4 < y) :
    HasDerivAt (eta1fun T) (eta2fun T y) y := by
  have hx : 1+vfun T y ≠ 0 := by have h := v_gt T y hy; linarith
  have hd := (p_deriv T y).mul ((((v_deriv T y).const_add 1).inv hx).const_add 1)
  convert hd using 1 <;> try rfl
  all_goals
    try dsimp [eta1fun, eta2fun]
    ring

theorem solution : ∀ T : ℝ, 300 ≤ T → ∃ η η1 η2 : ℝ → ℝ, ContDiffOn ℝ ∞ η (Set.Ioi (-1/4)) ∧ (∀ y, -1/4 < y → 0 < η y ∧ HasDerivAt η (η1 y) y ∧ HasDerivAt η1 (η2 y) y) ∧ (∀ y, 0 ≤ y → 0 ≤ η1 y ∧ η1 y ≤ 2 ∧ 2 ≤ η y ∧ η2 y < 0 ∧ η y ≤ 2 + 2 * min y (T + 1) ∧ η y + η1 y ^ 2 / (-η2 y) ≤ 8 * (1 + (min y (T + 1)) ^ 2)) ∧ (∀ y, T - 1 ≤ y → y ≤ T + 1 → 3 / 16 ≤ -η2 y ∧ T ≤ η y)  := by
  intro T hT
  refine ⟨etafun T, eta1fun T, eta2fun T, eta_smooth T, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨eta_pos T y hy, eta_deriv T y hy, eta1_deriv T y hy⟩
  · intro y hy
    exact eta_bounds T y (by linarith) hy
  · intro y h1 h2
    exact eta_mid T y (by linarith) h1 h2

#print axioms solution
