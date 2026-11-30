-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_positiveCpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:29.33821+00:00
-- url     : https://prove2.me/submissions/f4f6b9eb-ff90-4b89-92a2-9bbe2495f31b

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
namespace DirichletTransform
theorem _root_.solution {a : ℂ} (ha : 1 < a.re) (x : ℝ) :
    HasDerivAt (positiveCpow a) (a * positiveCpow (a - 1) x) x := by
  have ha0 : a ≠ 0 := by intro h; norm_num [h] at ha
  have ham : 0 < (a - 1).re := by simp only [sub_re, one_re]; linarith
  have ham0 : a - 1 ≠ 0 := by intro h; simp [h] at ham
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [show positiveCpow (a - 1) x = (x : ℂ) ^ (a - 1) by simp [positiveCpow, hx]]
    apply (hasDerivAt_ofReal_cpow_const hx.ne' ha0).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [positiveCpow, hy]
  · rw [show a * positiveCpow (a - 1) 0 = 0 by simp [positiveCpow]]
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x < 0 := hx
      simp [slope, positiveCpow, not_lt.mpr hx'.le]
    · have hlim := ((continuous_ofReal_cpow_const ham).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [ofReal_zero, zero_cpow ham0] at hlim
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx')
      simp only [slope, vsub_eq_sub, sub_zero, positiveCpow, hx', if_true,
        lt_self_iff_false, if_false, sub_zero, Complex.real_smul, ofReal_inv]
      rw [cpow_sub _ _ hx0, cpow_one]
      ring
  · rw [show a * positiveCpow (a - 1) x = 0 by
      simp [positiveCpow, not_lt.mpr hx.le]]
    apply (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    simp [positiveCpow, not_lt.mpr hy.le]
end DirichletTransform
