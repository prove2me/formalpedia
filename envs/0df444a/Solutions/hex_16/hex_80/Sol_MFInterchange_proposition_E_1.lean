-- Prove2me | solution 1 for MFInterchange.proposition_E_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:10:42.165174+00:00
-- url     : https://prove2.me/submissions/4356b703-5033-4526-a0ed-e721d5b2cec8

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
open MFInterchange Set Real Filter Topology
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

private theorem twice_log_lower {D r : ℝ} (hr : 1 < r) (hD : r ≤ D) :
    2 * log D ≤ log r + D * (log r / (r - 1)) := by
  have hr0 : 0 < r := by linarith
  have hD0 : 0 < D := by linarith
  have hp : 0 < r+1 := by linarith
  have hm : 0 < r-1 := by linarith
  have h := (log_bounds hr).1
  have hfrac : 2 / (r+1) ≤ log r / (r-1) := by
    rw [le_div_iff₀ hm]
    convert h.le using 1 <;> ring
  have h₁ := log_le_sub_one_of_pos (div_pos hD0 hp)
  have h₂ := log_le_sub_one_of_pos (div_pos hp hr0)
  rw [log_div hD0.ne' hp.ne'] at h₁
  rw [log_div hp.ne' hr0.ne'] at h₂
  have hh : (r+1)/r - 1 ≤ 2/(r+1) := by field_simp <;> nlinarith
  have hm' := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ D-r+1 by linarith)
  have e : (D-r+1)*(2/(r+1)) = 2*(D/(r+1)-1+2/(r+1)) := by field_simp <;> ring
  have e' : log r + D*(log r/(r-1)) = 2*log r + (D-r+1)*(log r/(r-1)) := by field_simp <;> ring
  linarith

private theorem beta_min_strict {d : ℕ} (hd : 3 ≤ d) :
    log ((d : ℝ) * log d) + 1 < βmin d := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hld : 1 < log d := (Real.lt_log_iff_exp_lt hd0).mpr (exp_one_lt_three.trans_le hd')
  have hl0 : 0 < log d := by linarith
  let A := log ((d : ℝ) * log d) + 1
  let R := exp (A+1)
  have hR : 0 < R := exp_pos _
  have hgap : A < 2*log d := by
    dsimp [A]; rw [log_mul hd0.ne' hl0.ne']
    linarith [log_lt_sub_one_of_pos hl0 hld.ne']
  let eps := min (2*log d-A) (min 1 ((d:ℝ)*log d / R^2))
  have heps : 0 < eps := lt_min (sub_pos.mpr hgap) (lt_min zero_lt_one (by positivity))
  apply lt_of_lt_of_le (show A < A+eps by linarith)
  apply le_csInf (nonempty_Ioi.image _)
  rintro _ ⟨r, hr, rfl⟩
  have hr1 := mem_Ioi.mp hr
  have hr0 : 0 < r := by linarith
  have hm : 0 < r-1 := by linarith
  have hlog := log_pos hr1
  have split : βd d r = log r + d * (log r/(r-1)) := by unfold βd; field_simp <;> ring
  rw [split]
  by_cases hrd : r ≤ d
  · exact (show A+eps ≤ 2*log d by have he : eps ≤ 2*log d-A := min_le_left _ _; linarith).trans (twice_log_lower hr1 hrd)
  have hdr := le_of_not_ge hrd
  by_cases hrR : R ≤ r
  · have hb := log_le_log hR hrR
    dsimp [R] at hb; rw [log_exp] at hb
    have hle : eps ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [mul_nonneg hd0.le (div_nonneg hlog.le hm.le)]
  have hA := log_le_sub_one_of_pos (div_pos (mul_pos hd0 hl0) hr0)
  rw [log_div (mul_pos hd0 hl0).ne' hr0.ne'] at hA
  have hRr : r*(r-1) ≤ R^2 := by nlinarith [mul_self_le_mul_self hr0.le (le_of_not_ge hrR)]
  have hs := div_le_div_of_nonneg_left (mul_nonneg hd0.le hl0.le) (mul_pos hr0 hm) hRr
  have hle : eps ≤ (d:ℝ)*log d/R^2 := (min_le_right _ _).trans (min_le_right _ _)
  have hid : (d:ℝ)*log d/r + (d:ℝ)*log d/(r*(r-1)) = d*(log d/(r-1)) := by field_simp <;> ring
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (log_le_log hd0 hdr) hm.le) hd0.le
  change log ((d : ℝ) * log d) + 1 + eps ≤ _
  linarith

end InterchangePort

namespace InterchangePort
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
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with d hd
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℝ) < d := by linarith
    have hlog : 0 < log d := log_pos (by linarith)
    have hh := (beta_min_strict hd).le
    rw [log_mul hd0.ne' hlog.ne'] at hh
    exact sub_nonneg.mpr hh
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

open InterchangePort in
theorem solution :
    (∀ d : ℕ, 3 ≤ d →
      Real.log ((d : ℝ) * Real.log d) + 1 < βmin d ∧
      βmin d ≤ (1 + 1 / Real.log d) * Real.log (1 + (d : ℝ) * Real.log d)) ∧
    Tendsto (fun d : ℕ => βmin d - (Real.log d + Real.log (Real.log d) + 1)) atTop (𝓝 0) := by
  refine ⟨fun d hd => ⟨beta_min_strict hd, beta_trial_upper ?_⟩, beta_min_asymptotic⟩
  exact_mod_cast (show 1 < d by omega)
