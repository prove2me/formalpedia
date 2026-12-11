-- Prove2me | solution 1 for MFInterchange.proposition_3_6
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:58:39.838247+00:00
-- url     : https://prove2.me/submissions/0c230fe4-da03-448d-b824-214a6121a835

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
open MFInterchange Set
namespace InterchangePort

private theorem log_bounds {x : ℝ} (hx : 1 < x) :
    2 * (x - 1) / (x + 1) < Real.log x ∧ 2 * Real.log x < x - x⁻¹ := by
  have hinc {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 1))
      (hd : ∀ y > 1, 0 < deriv f y) : f 1 < f x :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hc
      (fun y hy => hd y (by simpa using hy)) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  have hlow := hinc (f := fun y => Real.log y - 2 * (y - 1) / (y + 1))
    (by fun_prop (disch := intro a ha; have := mem_Ici.mp ha; linarith)) (by
      intro y hy
      have yp : 0 < y := by linarith
      have yp' : 0 < y + 1 := by linarith
      have hh := (Real.hasDerivAt_log yp.ne').sub
        ((((hasDerivAt_id y).sub_const 1).const_mul 2).div ((hasDerivAt_id y).add_const 1) yp'.ne')
      have hh' : HasDerivAt (fun y : ℝ => Real.log y - 2 * (y-1)/(y+1)) _ y := hh
      rw [hh'.deriv]
      dsimp
      field_simp
      nlinarith [sq_pos_of_pos (sub_pos.mpr hy)])
  have hhigh := hinc (f := fun y => y - y⁻¹ - 2 * Real.log y)
    (by fun_prop (disch := intro a ha; have := mem_Ici.mp ha; linarith)) (by
      intro y hy
      have yp : 0 < y := by linarith
      have hh := ((hasDerivAt_id y).sub (hasDerivAt_inv yp.ne')).sub
        ((Real.hasDerivAt_log yp.ne').const_mul 2)
      have hh' : HasDerivAt (fun y : ℝ => y - y⁻¹ - 2 * Real.log y) _ y := hh
      rw [hh'.deriv]
      field_simp
      nlinarith [sq_pos_of_pos (sub_pos.mpr hy)])
  norm_num at hlow hhigh
  constructor <;> linarith

theorem transition_order {d : ℕ} (hd : 3 ≤ d) :
    βmin d < βc d ∧ βc d < d := by
  let y : ℝ := d - 1
  have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  have hy : 1 < y := by dsimp [y]; linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hd_eq : (d : ℝ) = y + 1 := by dsimp [y]; ring
  obtain ⟨hl,hu⟩ := log_bounds hy
  have hval : βd d y = βc d := by
    unfold βd βc
    rw [hd_eq]; ring_nf
  have hderiv : deriv (βd d) y ≠ 0 := by
    have hh := ((((hasDerivAt_id y).add_const (d : ℝ)).sub_const 1).div
      ((hasDerivAt_id y).sub_const 1) hy1.ne').mul (Real.hasDerivAt_log hy0.ne')
    change deriv (fun r : ℝ => (r + d - 1) / (r - 1) * Real.log r) y ≠ 0
    have hh' : HasDerivAt (fun r : ℝ => (r+d-1)/(r-1)*Real.log r) _ y := hh
    rw [hh'.deriv]
    dsimp
    rw [hd_eq]
    rw [div_lt_iff₀ (by linarith : 0 < y+1)] at hl
    intro he
    field_simp at he
    nlinarith [mul_pos hy0 (show 0 < Real.log y * (y + 1) - 2 * (y - 1) by linarith)]
  have hb : BddBelow (βd d '' Ioi 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hr' := mem_Ioi.mp hr
    exact mul_nonneg (div_nonneg (by positivity [show 0 ≤ r + d - 1 by linarith]) (by linarith))
      (Real.log_nonneg hr'.le)
  constructor
  · rw [← hval]
    have hle := csInf_le hb (mem_image_of_mem (βd d) hy)
    refine hle.lt_of_ne fun he => hderiv ?_
    apply IsLocalMin.deriv_eq_zero
    filter_upwards [Ioi_mem_nhds hy] with r hr
    exact he ▸ (csInf_le hb (mem_image_of_mem (βd d) hr))
  · unfold βc
    rw [hd_eq]
    have hh := (lt_div_iff₀ hy0).mp (show 2 * Real.log y < (y^2 - 1) / y by
      convert hu using 1 <;> field_simp)
    rw [show y+1-1=y by ring, show y+1-2=y-1 by ring, div_mul_eq_mul_div]
    exact (div_lt_iff₀ hy1).mpr (by nlinarith)
end InterchangePort
open MFInterchange Real Filter Set
open scoped Topology
namespace InterchangePort

/-- The variational lower bound needed for the spinodal asymptotic applies uniformly in the trial parameter. -/
private theorem beta_trial_lower {D r : ℝ} (hD : 1 < D) (hr : 1 < r)
    (hlarge : 2 * log D ≤ D / exp 2) :
    log D + log (log D) + 1 ≤ (r + D - 1) / (r - 1) * log r := by
  have hDp : 0 < D := by linarith
  have hrp : 0 < r := by linarith
  have hlog := log_pos hr
  have hlogD := log_pos hD
  have hden : 0 < r-1 := by linarith
  have split : (r+D-1)/(r-1)*log r = log r + D * (log r / (r-1)) := by field_simp; ring
  rw [split]
  by_cases hrd : D ≤ r
  · have hz := Real.log_le_sub_one_of_pos (div_pos (mul_pos hDp hlogD) hrp)
    rw [Real.log_div (mul_pos hDp hlogD).ne' hrp.ne', Real.log_mul hDp.ne' hlogD.ne'] at hz
    have h₁ : D * log D / r ≤ D * (log r / (r-1)) := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hDp.le
      exact (div_le_div_of_nonneg_right (Real.log_le_log hDp hrd) hrp.le).trans
        (div_le_div_of_nonneg_left hlog.le hden (by linarith))
    linarith
  have upper : log D + log (log D) + 1 ≤ 2 * log D := by
    linarith [Real.log_le_sub_one_of_pos hlogD]
  apply upper.trans
  by_cases hsmall : r ≤ exp 2
  · have hz := Real.log_le_sub_one_of_pos (inv_pos.mpr hrp)
    rw [Real.log_inv] at hz
    have hfrac : 1/r ≤ log r/(r-1) := by
      rw [le_div_iff₀ hden]
      calc 1/r*(r-1) = 1-r⁻¹ := by field_simp
      _ ≤ _ := by linarith
    have hinv : D / exp 2 ≤ D / r := div_le_div_of_nonneg_left hDp.le hrp hsmall
    have hh := mul_le_mul_of_nonneg_left hfrac hDp.le
    linarith [show D * (1/r) = D/r by ring]
  · have hlog2 : 2 ≤ log r := (Real.le_log_iff_exp_le hrp).mpr (le_of_not_ge hsmall)
    have hz := Real.log_le_sub_one_of_pos (div_pos hDp hrp)
    rw [Real.log_div hDp.ne' hrp.ne'] at hz
    have hfrac : 2 / r ≤ log r / (r-1) :=
      (div_le_div_of_nonneg_right hlog2 hrp.le).trans
        (div_le_div_of_nonneg_left hlog.le hden (by linarith))
    have more := mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr (le_of_not_ge hrd))
    have hbase : log r ≤ r * (log r / (r-1)) := by
      rw [← mul_div_assoc, le_div_iff₀ hden]
      nlinarith
    linarith [show (D-r)*(2/r)=2*(D/r-1) by field_simp]

private theorem beta_trial_upper {d : ℕ} (hd : 1 < (d : ℝ)) :
    βmin d ≤ (1 + 1/log d) * log (1 + (d : ℝ)*log d) := by
  have hp := log_pos hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hb : BddBelow (βd d '' Ioi 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hr' := mem_Ioi.mp hr
    apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (log_nonneg hr'.le)
  have h := csInf_le hb (mem_image_of_mem (βd d)
    (show 1 + (d : ℝ) * log d ∈ Ioi 1 by simpa using mul_pos hd0 hp))
  unfold βmin
  apply h.trans_eq
  unfold βd
  congr 1
  field_simp
  ring

theorem beta_min_asymptotic :
    Tendsto (fun d : ℕ => βmin d - (log d + log (log d) + 1)) atTop (𝓝 0) := by
  have hn : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp hn
  have hr : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hdlog : Tendsto (fun d : ℕ => (((d : ℝ)*log d)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hn.atTop_mul_atTop₀ hl)
  have hlinv : Tendsto (fun d : ℕ => (log d)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hl
  have hl1 : Tendsto (fun d : ℕ => log (1 + ((d : ℝ)*log d)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp
      (show Tendsto (fun d : ℕ => 1 + ((d : ℝ)*log d)⁻¹) atTop (𝓝 1) by
        simpa using tendsto_const_nhds.add hdlog)
  have he : Tendsto (fun d : ℕ => log (log d) / log d +
      (1 + (log d)⁻¹) * log (1 + ((d : ℝ)*log d)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hr.comp hl).add ((tendsto_const_nhds.add hlinv).mul hl1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · have small := (hr.comp hn).eventually_lt_const (by positivity : (0:ℝ) < 1 / (2 * exp 2))
    filter_upwards [small, hn.eventually_gt_atTop 1] with d hsmall hd
    apply sub_nonneg.mpr
    unfold βmin
    have hlarge : 2 * log d ≤ (d : ℝ) / exp 2 := by
      change log d / d < _ at hsmall
      have hd0 : 0 < (d : ℝ) := by linarith
      apply (le_div_iff₀ (exp_pos 2)).mpr
      field_simp at hsmall
      linarith
    apply le_csInf (nonempty_Ioi.image _)
    rintro _ ⟨r, hr, rfl⟩
    exact beta_trial_lower hd hr hlarge
  · filter_upwards [hn.eventually_gt_atTop 1] with d hd
    have hd0 : 0 < (d : ℝ) := by linarith
    have hp := log_pos hd
    have le := beta_trial_upper hd
    have hprod : 1 + (d : ℝ) * log d = (d * log d) * (1 + ((d : ℝ) * log d)⁻¹) := by
      rw [mul_add, mul_one, mul_inv_cancel₀ (mul_pos hd0 hp).ne', add_comm]
    rw [hprod, log_mul (mul_pos hd0 hp).ne' (by positivity), log_mul hd0.ne' hp.ne'] at le
    apply (sub_le_iff_le_add.mpr (le.trans_eq ?_))
    field_simp
    ring
end InterchangePort

open Filter Topology MFInterchange

theorem solution :
    Tendsto (fun d : ℕ => βmin d - (Real.log d + Real.log (Real.log d) + 1)) atTop (𝓝 0) ∧
    ∀ d : ℕ, 3 ≤ d → βmin d < βc d ∧ βc d < d :=
  ⟨InterchangePort.beta_min_asymptotic, fun _ hd => InterchangePort.transition_order hd⟩
