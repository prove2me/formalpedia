-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_strip2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T03:17:48.565889+00:00
-- url     : https://prove2.me/submissions/c06e7b39-0a48-482a-a9fb-453ed957c1d5

import Theorems.hex_91.hex_79.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p043
import Theorems.hex_79.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p044
import Theorems.hex_2e.hex_e2.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p071
import Theorems.hex_17.hex_db.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p080
import Theorems.hex_8d.hex_42.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p045
import Theorems.hex_18.hex_b5.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p033
import Theorems.hex_ab.hex_00.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p076
import Theorems.hex_b0.hex_a6.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p061
import Theorems.hex_db.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p083
import Theorems.hex_53.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p009
import Theorems.hex_c2.hex_60.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p073
import Theorems.hex_1a.hex_e3.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p002
import Theorems.hex_d7.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p060
import Theorems.hex_4f.hex_15.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p059
import Theorems.hex_fb.hex_7e.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p029
import Theorems.hex_09.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p057
import Theorems.hex_e1.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p086
import Theorems.hex_43.hex_1a.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p041
import Theorems.hex_21.hex_ae.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p078
import Theorems.hex_c2.hex_b6.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p085
import Theorems.hex_a9.hex_25.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p040
import Theorems.hex_49.hex_2b.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p070
import Theorems.hex_4e.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p025
import Theorems.hex_4b.hex_88.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p028
import Theorems.hex_a9.hex_b2.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p026
import Theorems.hex_21.hex_8c.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p005
import Theorems.hex_39.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p001
import Theorems.hex_7c.hex_40.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p039
import Theorems.hex_31.hex_bc.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p022
import Theorems.hex_97.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p069
import Theorems.hex_ca.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p032
import Theorems.hex_24.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p068
import Theorems.hex_5c.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p031
import Theorems.hex_76.hex_cc.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p030
import Theorems.hex_13.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p081
import Theorems.hex_71.hex_63.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p077
import Theorems.hex_6a.hex_a7.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p074
import Theorems.hex_fa.hex_15.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p079
import Theorems.hex_11.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p021
import Theorems.hex_db.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p036
import Theorems.hex_41.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p027
import Theorems.hex_03.hex_68.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p046
import Theorems.hex_58.hex_6b.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p020
import Theorems.hex_74.hex_34.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p067
import Theorems.hex_c6.hex_6b.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p015
import Theorems.hex_cb.hex_66.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p037
import Theorems.hex_5b.hex_4e.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p019
import Theorems.hex_53.hex_87.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p038
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic


set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

namespace HlawkaTwoPlusTwo

open Filter Set
open scoped Topology

noncomputable def signedPower (r x : ℝ) : ℝ := if 0 ≤ x then x^r else -(-x)^r

theorem signedPower_of_nonpos {r x : ℝ} (hr : 0 < r) (hx : x ≤ 0) :
    signedPower r x = -(-x)^r := by
  by_cases h : x = 0
  · subst x
    simp [signedPower,Real.zero_rpow hr.ne']
  · simp [signedPower,(lt_of_le_of_ne hx h).not_ge]

/-- Convexity orders equal-length power increments. -/
theorem translated_power_difference {r c x y : ℝ} (hr : 1 ≤ r)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (c+x)^r-x^r ≤ (c+y)^r-y^r := by
  rcases hxy.eq_or_lt with h | h
  · simp [h]
  let a := (y-x)/(c+y-x)
  let b := c/(c+y-x)
  have hd : 0<c+y-x := by linarith
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr h.le) hd.le
  have hb : 0≤b := div_nonneg hc hd.le
  have hab : a+b=1 := by dsimp only [a,b]; field_simp; ring
  have hleft : a*x+b*(c+y)=c+x := by dsimp only [a,b]; field_simp; ring
  have hright : b*x+a*(c+y)=y := by dsimp only [a,b]; field_simp; ring
  have hy : 0 ≤ c+y := add_nonneg hc (hx.trans h.le)
  have h₁ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) ha hb hab
  have h₂ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) hb ha (by linarith only [hab])
  simp only [smul_eq_mul,hleft,hright] at h₁ h₂
  nlinarith only [h₁,h₂,congrArg (fun z : ℝ ↦ z*x^r) hab,
    congrArg (fun z : ℝ ↦ z*(c+y)^r) hab]

theorem power_superadditive {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^r+y^r ≤ (x+y)^r := by
  have h := translated_power_difference (r:=r) (c:=x) (x:=0) (y:=y) hr hx le_rfl hy
  simp only [add_zero,Real.zero_rpow (zero_lt_one.trans_le hr).ne',sub_zero] at h
  linarith only [h]

private theorem abs_power_derivative (x : ℝ) {p : ℝ} (hp : 2 < p) :
    HasDerivAt (fun t : ℝ ↦ |t|^p) (p*signedPower (p-1) x) x := by
  have hPos (t : ℝ) (ht : 0 < t) : t^(p-2)*t=t^(p-1) := by
    calc
      _ = t^(p-2)*t^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht, show p-2+1=p-1 by ring]
  have hEq : |x|^(p-2)*x = signedPower (p-1) x := by
    rcases lt_trichotomy x 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg,signedPower_of_nonpos (by linarith) hneg.le, ← hPos (-x) (neg_pos.mpr hneg)]
      ring
    · subst x
      simp [signedPower,Real.zero_rpow (by linarith : p-1 ≠ 0)]
    · rw [abs_of_pos hpos,signedPower,if_pos hpos.le,hPos x hpos]
  convert hasDerivAt_abs_rpow x (by linarith : 1<p) using 1
  rw [mul_assoc,hEq]

private theorem signedPower_factor {r x : ℝ} (hr : 1<r) :
    signedPower r x=x*|x|^(r-1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos (by linarith) h.le,abs_of_neg h,
      show (-x)^r=(-x)^(1:ℝ)*(-x)^(r-1) by rw [← Real.rpow_add (neg_pos.mpr h)]; congr 1; ring,
      Real.rpow_one]
    ring
  · simp [h,signedPower,Real.zero_rpow (by linarith : r≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,
      show x^r=x^(1:ℝ)*x^(r-1) by rw [← Real.rpow_add h]; congr 1; ring,
      Real.rpow_one]

theorem signedPower_derivative {r x : ℝ} (hr : 1<r) :
    HasDerivAt (signedPower r) (r*|x|^(r-1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have d := ((Real.hasDerivAt_rpow_const (p := r) (x := -x)
      (Or.inl (neg_ne_zero.mpr h.ne))).comp x (hasDerivAt_id x).neg).neg
    have near : ∀ᶠ y in 𝓝 x, y<0 := isOpen_Iio.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ -(-y)^r) := by
      filter_upwards [near] with y hy
      exact signedPower_of_nonpos (by linarith) hy.le
    rw [abs_of_neg h]
    convert d.congr_of_eventuallyEq same using 1 <;> first | rfl | simp
  · subst x
    have rpos : 0<r-1 := by linarith
    have cont : Continuous (fun y : ℝ ↦ |y|^(r-1)) := continuous_abs.rpow_const (fun _ ↦ Or.inr rpos.le)
    have limit : Tendsto (fun y : ℝ ↦ |y|^(r-1)) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
      have at_zero := (cont.continuousAt (x := (0:ℝ))).continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
      simpa only [ContinuousWithinAt,abs_zero,Real.zero_rpow rpos.ne'] using at_zero
    rw [abs_zero,Real.zero_rpow rpos.ne',mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    refine limit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y≠0 := hy
    simp [signedPower_factor hr,smul_eq_mul,hy']
  · have d := Real.hasDerivAt_rpow_const (p := r) (x := x) (Or.inl h.ne')
    have near : ∀ᶠ y in 𝓝 x, 0<y := isOpen_Ioi.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ y^r) := by
      filter_upwards [near] with y hy
      simp [signedPower,hy.le]
    rw [abs_of_pos h]
    exact d.congr_of_eventuallyEq same


/-- The perspective of the power function along a line in mass and value. -/
noncomputable def powPerspective (p a b x v t : ℝ) : ℝ :=
  (a+b*t)*|(x+v*t)/(a+b*t)|^p

noncomputable def powPerspectiveDeriv (p a b x v t : ℝ) : ℝ :=
  b*|(x+v*t)/(a+b*t)|^p +
    p*(v*a-b*x)/(a+b*t)*signedPower (p-1) ((x+v*t)/(a+b*t))

private theorem affine_derivative (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a+b*s) b t := by
  convert ((hasDerivAt_id t).const_mul b).const_add a using 1 <;> first | rfl | simp

private theorem affine_quotient_derivative (a b x v t : ℝ) (h : a+b*t≠0) :
    HasDerivAt (fun s : ℝ ↦ (x+v*s)/(a+b*s)) ((v*a-b*x)/(a+b*t)^2) t := by
  convert (affine_derivative x v t).div (affine_derivative a b t) h using 1 <;> first | rfl | ring

theorem powPerspective_hasDerivAt (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspective p a b x v) (powPerspectiveDeriv p a b x v t) t := by
  let y := (x+v*t)/(a+b*t)
  have d := (affine_derivative a b t).mul
    ((abs_power_derivative y hp).comp t (affine_quotient_derivative a b x v t hm.ne'))
  convert d using 1 <;> try rfl
  dsimp [powPerspectiveDeriv,y]
  field_simp [hm.ne']

theorem powPerspective_hasDerivAt2 (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspectiveDeriv p a b x v)
      (p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3) t := by
  let y := (x+v*t)/(a+b*t)
  have quotient := affine_quotient_derivative a b x v t hm.ne'
  have one := ((abs_power_derivative y hp).comp t quotient).const_mul b
  have inner := ((hasDerivAt_const t (p*(v*a-b*x))).div (affine_derivative a b t) hm.ne')
  have two := inner.mul ((signedPower_derivative (x := y) (r := p-1) (by linarith)).comp t quotient)
  convert one.add two using 1 <;> try rfl
  dsimp [y]
  rw [show p-1-1=p-2 by ring]
  field_simp [hm.ne']
  ring


theorem powPerspective_tangent {p a b x v s : ℝ} (hp : 2<p) (hs : 0≤s)
    (hm : ∀ t ∈ Icc 0 s, 0<a+b*t) :
    powPerspective p a b x v 0+s*powPerspectiveDeriv p a b x v 0≤powPerspective p a b x v s := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  let F := powPerspective p a b x v
  let D := powPerspectiveDeriv p a b x v
  let DD (t : ℝ) := p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3
  have d t ht : HasDerivAt F (D t) t := powPerspective_hasDerivAt p a b x v t hp (hm t ht)
  have dd t ht : HasDerivAt D (DD t) t := powPerspective_hasDerivAt2 p a b x v t hp (hm t ht)
  have cv : ConvexOn ℝ (Icc 0 s) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 s) (fun t ht ↦ (d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (d t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (dd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        dsimp only [DD]
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)) (pow_nonneg (hm t (interior_subset ht)).le _))
  have slope := cv.le_slope_of_hasDerivAt (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩)
    (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h (d 0 ⟨le_rfl,hs⟩)
  rw [slope_def_field,sub_zero] at slope
  have scaled := (le_div_iff₀ h).mp slope
  change F 0+s*D 0≤F s
  linarith only [scaled]


theorem signedPower_mul_self {r x : ℝ} (hr : 0<r) : signedPower r x*x=|x|^(r+1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos hr h.le,abs_of_neg h,Real.rpow_add (neg_pos.mpr h),Real.rpow_one]
    ring
  · simp [h,Real.zero_rpow (by linarith : r+1≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,Real.rpow_add h,Real.rpow_one]

theorem zero_strip_first_variation {p u b F y c : ℝ} (hp : 2<p) (hu : 0<u) :
    powPerspectiveDeriv p u (-u) F (-c*y) 0 -
      powPerspectiveDeriv p u (b-u) F ((1-c)*y) 0 =
    (p-1)*b*|F/u|^p-p*y*signedPower (p-1) (F/u) := by
  have moment := signedPower_mul_self (x := F/u) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring] at moment
  unfold powPerspectiveDeriv
  simp only [mul_zero,add_zero]
  rw [← moment]
  field_simp [hu.ne']
  ring


theorem signedPower_strong_monotone {r x y : ℝ} (hr : 1≤r) (hxy : x≤y) :
    (2:ℝ)^(1-r)*(y-x)^r≤signedPower r y-signedPower r x := by
  have hr₀ : 0<r := zero_lt_one.trans_le hr
  have hgap : 0≤y-x := sub_nonneg.mpr hxy
  have hc : (2:ℝ)^(1-r)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hdiff := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hgap r)
  rw [one_mul] at hdiff
  by_cases hx : 0≤x
  · simp only [signedPower,if_pos hx,if_pos (hx.trans hxy)]
    have h := power_superadditive hr hx hgap
    rw [show x+(y-x)=y by ring] at h
    linarith only [h,hdiff]
  by_cases hy : y≤0
  · rw [signedPower_of_nonpos hr₀ hy,signedPower_of_nonpos hr₀ (hxy.trans hy)]
    have h := power_superadditive hr (neg_nonneg.mpr hy) hgap
    rw [show -y+(y-x)= -x by ring] at h
    linarith only [h,hdiff]
  · have hx' := neg_nonneg.mpr (le_of_not_ge hx)
    have hy' := (le_of_not_ge hy : 0≤y)
    have convex := (convexOn_rpow hr).2 (show -x∈Ici 0 from hx') (show y∈Ici 0 from hy')
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at convex
    rw [show (1/2:ℝ)* -x+1/2*y=(y-x)/2 by ring,Real.div_rpow hgap (by norm_num)] at convex
    have scale : (2:ℝ)^(1-r)=2/(2:ℝ)^r := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
    rw [scale,div_mul_eq_mul_div,signedPower_of_nonpos hr₀ (le_of_not_ge hx),signedPower,if_pos hy']
    rw [show 2*(y-x)^r/(2:ℝ)^r=2*((y-x)^r/(2:ℝ)^r) by ring]
    linarith only [convex]

private theorem power_bregman_of_le {p a b : ℝ} (hp : 2<p) (hab : a≤b) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*(b-a)^p≤|b|^p := by
  rcases hab.eq_or_lt with h | h
  · subst b
    simp [Real.zero_rpow (by linarith : p≠0)]
  let C := (2:ℝ)^(2-p)
  let F (t : ℝ) := |t|^p-|a|^p-p*signedPower (p-1) a*(t-a)-C*(t-a)^p
  have df (t : ℝ) : HasDerivAt F
      (p*signedPower (p-1) t-p*signedPower (p-1) a-C*(p*(t-a)^(p-1))) t := by
    have linear := (hasDerivAt_id t).sub_const a
    have constant := (abs_power_derivative t hp).sub_const (|a|^p)
    have power := (Real.hasDerivAt_rpow_const (x := t-a) (p := p) (Or.inr (by linarith))).comp t linear
    convert (constant.sub (linear.const_mul (p*signedPower (p-1) a))).sub (power.const_mul C) using 1 <;>
      first | rfl | ring
  have mono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t _ ↦ (df t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (df t).hasDerivWithinAt)
    intro t ht
    have hat : a≤t := (interior_subset ht).1
    have bound := signedPower_strong_monotone (r := p-1) (by linarith) hat
    rw [show 1-(p-1)=2-p by ring] at bound
    change C*(t-a)^(p-1)≤_ at bound
    have scaled := mul_le_mul_of_nonneg_left bound (by linarith : 0≤p)
    nlinarith only [scaled]
  have hF : F a≤F b := mono ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h.le
  dsimp only [F,C] at hF
  simp only [sub_self,mul_zero,Real.zero_rpow (by linarith : p≠0)] at hF
  linarith only [hF]

/-- A uniform lower bound for the power divergence, valid across zero. -/
theorem power_bregman {p a b : ℝ} (hp : 2<p) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*|b-a|^p≤|b|^p := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact power_bregman_of_le hp h
  · have hNeg := power_bregman_of_le hp (neg_le_neg h)
    rw [abs_neg,abs_neg,show -b-(-a)=a-b by ring] at hNeg
    rw [abs_of_nonpos (sub_nonpos.mpr h),show -(b-a)=a-b by ring]
    simp only [signedPower_factor (show 1<p-1 by linarith),abs_neg] at hNeg ⊢
    nlinarith only [hNeg]



end HlawkaTwoPlusTwo

end

section

open Set
open scoped BigOperators

namespace HlawkaDualInterpolation

theorem convex_negative_power {r : ℝ} (hr : r≤0) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ ↦ x^r) := by
  have slope (x : ℝ) (hx : 0<x) : HasDerivAt (fun x : ℝ ↦ x^r) (r*x^(r-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have differentiable : DifferentiableOn ℝ (fun x : ℝ ↦ x^r) (Ioi 0) :=
    fun x hx ↦ (slope x hx).differentiableAt.differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi (0:ℝ)) differentiable.continuousOn
  · simpa only [interior_Ioi] using differentiable
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(slope x hx).deriv,(slope y hy).deriv]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hr

theorem negative_power_tangent {r x c : ℝ} (hr : r≤0) (hx : 0<x) (hc : 0<c) :
    c^r+(r*c^(r-1))*(x-c)≤x^r := by
  have convex := convex_negative_power hr
  have derivative : HasDerivAt (fun t : ℝ ↦ t^r) (r*c^(r-1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc.ne')
  rcases lt_trichotomy c x with h | h | h
  · have secant := convex.le_slope_of_hasDerivAt (by exact hc) (by exact hx) h derivative
    rw [slope_def_field] at secant
    have inequality := (le_div_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]
  · subst x
    simp
  · have secant := convex.slope_le_of_hasDerivAt (by exact hx) (by exact hc) h derivative
    rw [slope_def_field] at secant
    have inequality := (div_le_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]

private theorem quadratic_derivative (M x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (M/2)*y^2) (M*x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul (M/2) using 1 <;> first | rfl | (simp only [id_eq]; ring)

private theorem concave_sub_quadratic {lo hi M : ℝ} {F D DD : ℝ → ℝ}
    (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    ConcaveOn ℝ (Icc lo hi) (fun x : ℝ ↦ F x-(M/2)*x^2) := by
  have linear (x : ℝ) : HasDerivAt (fun y : ℝ ↦ M*y) M x := by
    simpa using (hasDerivAt_id x).const_mul M
  exact
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x ↦ D x-M*x) (f'' := fun x ↦ DD x-M)
      (convex_Icc lo hi) (hF.sub ((continuous_const.mul (continuous_id.pow 2)).continuousOn))
      (fun x hx ↦ (hD x hx).sub (quadratic_derivative M x).hasDerivWithinAt)
      (fun x hx ↦ (hDD x hx).sub (linear x).hasDerivWithinAt)
      (fun x hx ↦ sub_nonpos.mpr (hBound x hx))

/-- An upper bound on the second derivative controls the loss from using
endpoint lower bounds. -/
theorem lower_chord_of_second_derivative {lo hi M t : ℝ} {F D DD : ℝ → ℝ}
    (hInt : lo≤hi) (ht : 0≤t) (ht₁ : t≤1) (hM : 0≤M) (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    (1-t)*F lo+t*F hi-M*(hi-lo)^2/8 ≤ F ((1-t)*lo+t*hi) := by
  have concave := concave_sub_quadratic hF hD hDD hBound
  have h := concave.2 (show lo ∈ Icc lo hi from ⟨le_rfl,hInt⟩) (show hi ∈ Icc lo hi from ⟨hInt,le_rfl⟩)
    (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at h
  have hVariance : (1-t)*lo^2+t*hi^2-((1-t)*lo+t*hi)^2=t*(1-t)*(hi-lo)^2 := by ring
  have hMax : t*(1-t)≤1/4 := by nlinarith only [sq_nonneg (t-1/2)]
  have hScale := mul_le_mul_of_nonneg_left hMax (mul_nonneg (by positivity : 0≤M/2) (sq_nonneg (hi-lo)))
  nlinarith only [h,hScale,congrArg (fun x : ℝ ↦ M/2*x) hVariance]

theorem upper_taylor_of_second_derivative {s M : ℝ} {F D DD : ℝ → ℝ}
    (hs : 0≤s) (hF : ContinuousOn F (Icc 0 s)) (hD₀ : HasDerivAt F (D 0) 0)
    (hD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt F (D x) (interior (Icc 0 s)) x)
    (hDD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt D (DD x) (interior (Icc 0 s)) x)
    (hBound : ∀ x ∈ interior (Icc 0 s), DD x≤M) :
    F s≤F 0+s*D 0+(M/2)*s^2 := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  have concave := concave_sub_quadratic hF hD hDD hBound
  have secant := concave.slope_le_of_hasDerivAt
    (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩) (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h
    (hD₀.sub (quadratic_derivative M 0))
  rw [slope_def_field,sub_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero,mul_zero,sub_zero] at secant
  have scaled := (div_le_iff₀ h).mp secant
  linarith only [scaled]


/-- A lower bound on the scalar cap from the light weight and a cyclic trial. -/
theorem light_cap_lower {q K w : ℝ} (hq : 1≤q) (hK : 1≤K) (hw : 0≤w) (hw₂ : w≤1/2) :
    1+q*((1-2*w)*(1-1/K))≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  have Kpos : 0<K := zero_lt_one.trans_le hK
  have inv_nonneg : 0≤1/K := div_nonneg zero_le_one Kpos.le
  have inv_le : 1/K≤1 := (div_le_iff₀ Kpos).2 (by simpa using hK)
  have bi := (convexOn_rpow hq).2 (show (1/K)∈Ici 0 from inv_nonneg)
    (show (2-1/K)∈Ici 0 by exact sub_nonneg.mpr (inv_le.trans (by norm_num)))
    hw (by linarith : 0≤1-w) (by ring : w+(1-w)=1)
  simp only [smul_eq_mul] at bi
  have change_mean : w*(1/K)+(1-w)*(2-1/K)=1+(1-2*w)*(1-1/K) := by ring
  rw [change_mean] at bi
  have mean_change : 0≤(1-2*w)*(1-1/K) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr inv_le)
  exact (one_add_mul_self_le_rpow_one_add (by linarith only [mean_change]) hq).trans bi



end HlawkaDualInterpolation

end

section

open Set Real
open scoped BigOperators

namespace HlawkaDualHalfFar

private noncomputable def exponentPower (x p : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (Real.log x * p)

private theorem exponentPower_eq {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    exponentPower x p = x ^ p := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [exponentPower, Real.zero_rpow hp.ne']
  · simp [exponentPower, h.ne', Real.rpow_def_of_pos h]

private theorem exponentPower_derivative (x p : ℝ) :
    HasDerivAt (exponentPower x) (Real.log x * exponentPower x p) p := by
  by_cases hx : x = 0
  · subst x
    rw [show exponentPower 0 = fun _ ↦ 0 by funext q; simp [exponentPower]]
    simpa using hasDerivAt_const p (0 : ℝ)
  · rw [show exponentPower x = fun t ↦ Real.exp (Real.log x * t) by
      funext q; simp [exponentPower, hx]]
    convert (((hasDerivAt_id' p).const_mul (Real.log x)).exp) using 1
    ring

private theorem exponentPower_curvature {x p : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hp : (27/10 : ℝ) ≤ p) :
    0 ≤ Real.log x ^ 2 * exponentPower x p ∧
    Real.log x ^ 2 * exponentPower x p ≤ (2/25 : ℝ) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    norm_num [exponentPower]
  have hp₀ : 0 < p := by linarith
  rw [exponentPower_eq h.le hp₀, Real.rpow_def_of_pos h]
  refine ⟨by positivity, ?_⟩
  let y := -Real.log x * p / 2
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos h.le hx₁)) hp₀.le) (by norm_num)
  have scaled : (y * Real.exp (-y)) ^ 2 ≤ Real.exp (-1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (Real.mul_exp_neg_le_exp_neg_one y) 2
  have hsv : Real.exp (2 : ℝ) ≥ 7 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2:ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ] at hsum ⊢
    exact hsum
  have hexp : Real.exp (-1 : ℝ) ^ 2 ≤ 1 / 7 := by
    rw [pow_two, ← Real.exp_add, show (-1:ℝ)+(-1) = -(2:ℝ) by norm_num, Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7) hsv
  have hform : (y * Real.exp (-y)) ^ 2 =
      (p/2)^2 * (Real.log x ^ 2 * Real.exp (Real.log x * p)) := by
    rw [mul_pow, pow_two (Real.exp (-y)), ← Real.exp_add,
      show -y + -y = Real.log x * p by dsimp [y]; ring]
    dsimp [y]
    ring
  rw [hform] at scaled
  have hsmall : ((27/20 : ℝ)^2) * (Real.log x ^ 2 * Real.exp (Real.log x * p)) ≤
      (p/2)^2 * (Real.log x ^ 2 * Real.exp (Real.log x * p)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith only [hsmall.trans (scaled.trans hexp)]

/-- An exponent interval costs at most its squared width divided by fifty.
The positive perspectives have total coefficient two, and the negative
perspectives only decrease the second derivative. -/
theorem exponent_lower_chord {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {z : κ → ℝ} {lo hi t : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, x i ∈ Icc 0 1) (hz : ∀ i, z i ∈ Icc 0 1)
    (hm : ∑ i, a i ≤ 2) (hlo : (27/10:ℝ) ≤ lo) (hInt : lo ≤ hi)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1-t)*(∑ i, a i*(x i)^lo - ∑ i, b i*(z i)^lo) +
      t*(∑ i, a i*(x i)^hi - ∑ i, b i*(z i)^hi) - (hi-lo)^2/50 ≤
        (∑ i, a i*(x i)^((1-t)*lo+t*hi) - ∑ i, b i*(z i)^((1-t)*lo+t*hi)) := by
  let F p := ∑ i, a i*exponentPower (x i) p - ∑ i, b i*exponentPower (z i) p
  let D p := ∑ i, (a i * Real.log (x i))*exponentPower (x i) p -
    ∑ i, (b i * Real.log (z i))*exponentPower (z i) p
  let DD p := ∑ i, a i*(Real.log (x i)^2*exponentPower (x i) p) -
    ∑ i, b i*(Real.log (z i)^2*exponentPower (z i) p)
  have d p : HasDerivAt F (D p) p := by
    have left := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (x i) p).const_mul (a i))
    have right := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (z i) p).const_mul (b i))
    simpa only [F, D, mul_assoc] using left.fun_sub right
  have dd p : HasDerivAt D (DD p) p := by
    have left := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (x i) p).const_mul (a i * Real.log (x i)))
    have right := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (z i) p).const_mul (b i * Real.log (z i)))
    simpa only [D, DD, pow_two, mul_assoc] using left.fun_sub right
  have bound p (hp : p ∈ interior (Icc lo hi)) : DD p ≤ 4/25 := by
    have hp₀ := hlo.trans (interior_subset hp).1
    have hL : ∑ i, a i*(Real.log (x i)^2*exponentPower (x i) p) ≤ ∑ i, a i*(2/25:ℝ) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (exponentPower_curvature (hx i).1 (hx i).2 hp₀).2 (ha i)
    have hR : 0 ≤ ∑ i, b i*(Real.log (z i)^2*exponentPower (z i) p) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (exponentPower_curvature (hz i).1 (hz i).2 hp₀).1
    rw [← Finset.sum_mul] at hL
    dsimp only [DD]
    linarith only [hL, hR, hm]
  have chord := HlawkaDualInterpolation.lower_chord_of_second_derivative
    hInt ht ht₁ (by norm_num : (0:ℝ)≤4/25) (fun p _ ↦ (d p).continuousAt.continuousWithinAt)
    (fun p _ ↦ (d p).hasDerivWithinAt) (fun p _ ↦ (dd p).hasDerivWithinAt) bound
  have change p (hp : 0 < p) : F p = ∑ i, a i*(x i)^p - ∑ i, b i*(z i)^p := by
    simp only [F]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i * ·) (exponentPower_eq (hx i).1 hp)
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (b i * ·) (exponentPower_eq (hz i).1 hp)
  have hmean : lo ≤ (1-t)*lo+t*hi := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hInt)]
  rw [change lo (by linarith), change hi (by linarith), change _ (by linarith)] at chord
  nlinarith only [chord]


open HlawkaTwoPlusTwo

noncomputable def perspective (p m f : ℝ) : ℝ := m*|f/m|^p

theorem perspective_tangent {p m₀ f₀ m f : ℝ} (hp : 2 < p) (hm₀ : 0 < m₀) (hm : 0 < m) :
    ((1-p)*|f₀/m₀|^p)*m+(p*signedPower (p-1) (f₀/m₀))*f ≤ perspective p m f := by
  have hline (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < m₀ + (m-m₀)*t := by
    have h := mul_nonneg ht.1 hm.le
    rcases ht.2.eq_or_lt with h₁ | h₁
    · rw [h₁]; linarith
    · nlinarith only [mul_pos (sub_pos.mpr h₁) hm₀, h]
  have line := powPerspective_tangent (a := m₀) (b := m-m₀) (x := f₀) (v := f-f₀)
    hp (zero_le_one : (0:ℝ)≤1) hline
  have moment := signedPower_mul_self (x := f₀/m₀) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring] at moment
  simp only [powPerspective, powPerspectiveDeriv, mul_zero, add_zero, one_mul, mul_one,
    add_sub_cancel, perspective] at line ⊢
  convert line using 1
  rw [← moment]
  field_simp [hm₀.ne']
  ring

private theorem convex_abs_power {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun f : ℝ ↦ |f|^p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hTriangle : |a*x+b*y| ≤ a*|x|+b*|y| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  apply (Real.rpow_le_rpow (abs_nonneg _) hTriangle (zero_le_one.trans hp)).trans
  simpa only [smul_eq_mul] using (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab

theorem perspective_jensen {ι : Type*} [Fintype ι] {p M : ℝ} {l m f : ι → ℝ}
    (hp : 1 ≤ p) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, 0 < m i)
    (hM : 0 < M) (hMass : M = ∑ i, l i*m i) :
    perspective p M (∑ i, l i*f i) ≤ ∑ i, l i*perspective p (m i) (f i) := by
  let u i := l i*m i/M
  have hu i : 0 ≤ u i := div_nonneg (mul_nonneg (hl i) (hm i).le) hM.le
  have hu₁ : ∑ i, u i = 1 := by
    simp only [u, ← Finset.sum_div, ← hMass, div_self hM.ne']
  have eq_mean : (∑ i, u i*(f i/m i)) = (∑ i, l i*f i)/M := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [(hm i).ne', hM.ne']
  have j := (convex_abs_power hp).map_sum_le (t := Finset.univ) (w := u) (p := fun i ↦ f i/m i)
    (fun i _ ↦ hu i) hu₁ (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, eq_mean] at j
  have b := mul_le_mul_of_nonneg_left j hM.le
  unfold perspective
  rw [Finset.mul_sum] at b
  have same : ∑ i, M*(u i*|f i/m i|^p) = ∑ i, l i*(m i*|f i/m i|^p) := by
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [hM.ne']
  rwa [same] at b


/-- Integer powers certify both directions of each rational endpoint enclosure. -/
theorem power_enclosure {x lower upper : ℝ} {n d : ℕ}
    (hx : 0 ≤ x) (hl : 0 ≤ lower) (hu : 0 ≤ upper) (hd : 0 < d)
    (hL : lower^d ≤ x^n) (hU : x^n ≤ upper^d) :
    lower ≤ x^((n:ℝ)/d) ∧ x^((n:ℝ)/d) ≤ upper := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have exponent : ((n:ℝ)/d)*(d:ℝ)=(n:ℝ) := div_mul_cancel₀ _ hd'.ne'
  have value : (x^((n:ℝ)/d))^(d:ℝ)=x^n := by
    rw [← Real.rpow_mul hx, exponent, Real.rpow_natCast]
  have nonnegative := Real.rpow_nonneg hx ((n:ℝ)/d)
  refine ⟨(Real.rpow_le_rpow_iff hl nonnegative hd').1 ?_,
    (Real.rpow_le_rpow_iff nonnegative hu hd').1 ?_⟩
  · rwa [value, Real.rpow_natCast]
  · rwa [value, Real.rpow_natCast]


private theorem weighted_sum_swap {β T : Type*} [Fintype β] [Fintype T]
    (l : β → ℝ) (u : β → T → ℝ) :
    ∑ k, l k*(∑ i, u k i) = ∑ i, ∑ k, l k*u k i := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- A common tangent and convexity transfer a verified corner bound to a mixture. -/
theorem perspective_gap_of_vertices {β I J : Type*} [Fintype β] [Fintype I] [Fintype J]
    {p gap : ℝ} {l : β → ℝ} {c a b m f : I → ℝ} {n g : J → ℝ}
    {M F : β → I → ℝ} {N G : β → J → ℝ}
    (hp : 1 ≤ p) (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k = 1) (hc : ∀ i, 0 ≤ c i)
    (hn : ∀ j, 0 < n j) (hN : ∀ k j, 0 < N k j)
    (hm : ∀ i, m i = ∑ k, l k*M k i) (hf : ∀ i, f i = ∑ k, l k*F k i)
    (hn' : ∀ j, n j = ∑ k, l k*N k j) (hg : ∀ j, g j = ∑ k, l k*G k j)
    (lower : ∀ i, a i*m i+b i*f i ≤ perspective p (m i) (f i))
    (corners : ∀ k, gap ≤ ∑ i, c i*(a i*M k i+b i*F k i) - ∑ j, perspective p (N k j) (G k j)) :
    gap ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let avg (u : β → ℝ) := ∑ k, l k*u k
  have avg_sub (u v : β → ℝ) : avg (fun k ↦ u k-v k) = avg u-avg v := by
    simp only [avg, mul_sub, Finset.sum_sub_distrib]
  have hA i : avg (fun k ↦ c i*(a i*M k i+b i*F k i)) = c i*(a i*m i+b i*f i) := by
    rw [hm i, hf i]
    simp only [avg, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hB j : perspective p (n j) (g j) ≤ avg (fun k ↦ perspective p (N k j) (G k j)) := by
    rw [hg j]
    exact perspective_jensen hp hl (fun k ↦ hN k j) (hn j) (hn' j)
  calc
    gap = avg (fun _ ↦ gap) := by simp [avg, ← Finset.sum_mul, hl₁]
    _ ≤ avg (fun k ↦ ∑ i, c i*(a i*M k i+b i*F k i) - ∑ j, perspective p (N k j) (G k j)) := by
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (corners k) (hl k)
    _ = ∑ i, c i*(a i*m i+b i*f i) - ∑ j, avg (fun k ↦ perspective p (N k j) (G k j)) := by
      rw [avg_sub]
      congr 1
      · exact (weighted_sum_swap l (fun k i ↦ c i*(a i*M k i+b i*F k i))).trans
          (Finset.sum_congr rfl (fun i _ ↦ hA i))
      · exact weighted_sum_swap l (fun k j ↦ perspective p (N k j) (G k j))
    _ ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
      exact sub_le_sub (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (lower i) (hc i)))
        (Finset.sum_le_sum fun j _ ↦ hB j)


theorem perspective_gap_of_exponents {I J : Type*} [Fintype I] [Fintype J]
    {lo hi p : ℝ} {c m f : I → ℝ} {n g : J → ℝ}
    (hlo : (27/10:ℝ) ≤ lo) (hInt : lo < hi) (hp : p ∈ Icc lo hi)
    (hcm : ∀ i, 0 ≤ c i*m i) (hn : ∀ j, 0 ≤ n j)
    (hf : ∀ i, |f i/m i| ≤ 1) (hg : ∀ j, |g j/n j| ≤ 1) (hMass : ∑ i, c i*m i ≤ 2)
    (hL : (hi-lo)^2/50 ≤ ∑ i, c i*perspective lo (m i) (f i) - ∑ j, perspective lo (n j) (g j))
    (hU : (hi-lo)^2/50 ≤ ∑ i, c i*perspective hi (m i) (f i) - ∑ j, perspective hi (n j) (g j)) :
    0 ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let t := (p-lo)/(hi-lo)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hInt.le)
  have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr hInt)).2 (by linarith [hp.2])
  have hMix : (1-t)*lo+t*hi=p := by
    dsimp only [t]
    field_simp [ne_of_gt (sub_pos.mpr hInt)]
    ring
  have bound := exponent_lower_chord hcm hn (fun i ↦ ⟨abs_nonneg _,hf i⟩) (fun j ↦ ⟨abs_nonneg _,hg j⟩)
    hMass hlo hInt.le ht ht₁
  rw [hMix] at bound
  simp only [perspective] at hL hU ⊢
  simp only [mul_assoc] at bound
  have left := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht₁)
  have right := mul_le_mul_of_nonneg_left hU ht
  nlinarith only [bound, left, right]


theorem perspective_linear_lower {p m₀ f₀ m f a b e : ℝ}
    (hp : 2 < p) (hm₀ : 0 < m₀) (hm : 0 < m) (hf : |f| ≤ m)
    (hA : a+e ≤ (1-p)*|f₀/m₀|^p) (hB : |b-p*signedPower (p-1) (f₀/m₀)| ≤ e) :
    a*m+b*f ≤ perspective p m f := by
  have he : 0 ≤ e := (abs_nonneg _).trans hB
  have move : (b-p*signedPower (p-1) (f₀/m₀))*f≤e*m := by
    calc
      _ ≤ |(b-p*signedPower (p-1) (f₀/m₀))*f| := le_abs_self _
      _ = |b-p*signedPower (p-1) (f₀/m₀)| * |f| := abs_mul _ _
      _ ≤ _ := mul_le_mul hB hf (abs_nonneg _) he
  refine le_trans ?_ (perspective_tangent (f₀ := f₀) hp hm₀ hm)
  nlinarith only [move, mul_le_mul_of_nonneg_right hA hm.le]

theorem perspective_linear_upper {p m f lo hi a b : ℝ}
    (hp : 1 ≤ p) (hm : 0 < m) (hlo : lo ≤ f/m) (hhi : f/m ≤ hi)
    (hL : |lo|^p ≤ a+b*lo) (hU : |hi|^p ≤ a+b*hi) :
    perspective p m f ≤ a*m+b*f := by
  have limit : |f/m|^p ≤ a+b*(f/m) := by
    rcases (hlo.trans hhi).eq_or_lt with h | h
    · have hf : lo=f/m := hlo.antisymm (h ▸ hhi)
      rwa [← hf]
    let t := (f/m-lo)/(hi-lo)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h.le)
    have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr h)).2 (by linarith)
    have total : (1-t)*lo+t*hi=f/m := by
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h), hm.ne']
      ring
    have chord := (convex_abs_power hp).2 (mem_univ lo) (mem_univ hi)
      (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
    simp only [smul_eq_mul, total] at chord
    nlinarith only [chord, congrArg (fun u ↦ b*u) total, mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht₁),
      mul_le_mul_of_nonneg_left hU ht]
  have scaled := mul_le_mul_of_nonneg_left limit hm.le
  have normal : m*(a+b*(f/m))=a*m+b*f := by
    field_simp [hm.ne']
  rw [normal] at scaled
  exact scaled


abbrev Corner := Fin 2 × Fin 2 × Fin 2 × Fin 2

def cornerCoordinate {R : Type*} (lo hi : Fin 4 → R) (c : Corner) : Fin 4 → R :=
  ![if c.1=0 then lo 0 else hi 0, if c.2.1=0 then lo 1 else hi 1,
    if c.2.2.1=0 then lo 2 else hi 2, if c.2.2.2=0 then lo 3 else hi 3]

def mixedCoordinate {R : Type*} [Ring R] (lo hi t : Fin 4 → R) : Fin 4 → R :=
  fun i ↦ (1-t i)*lo i+t i*hi i

noncomputable def cornerWeight (t : Fin 4 → ℝ) (c : Corner) : ℝ :=
  (if c.1=0 then 1-t 0 else t 0)*(if c.2.1=0 then 1-t 1 else t 1)*
    (if c.2.2.1=0 then 1-t 2 else t 2)*(if c.2.2.2=0 then 1-t 3 else t 3)

theorem cornerWeight_nonnegative {t : Fin 4 → ℝ} (ht : ∀ i, t i ∈ Icc 0 1) (c : Corner) :
    0 ≤ cornerWeight t c := by
  unfold cornerWeight
  repeat' apply mul_nonneg
  all_goals split <;> first | exact sub_nonneg.mpr (ht _).2 | exact (ht _).1

theorem cornerWeight_total (t : Fin 4 → ℝ) : ∑ c, cornerWeight t c = 1 := by
  simp [cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

def lightMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]

def ray {R : Type*} [Ring R] (u : Fin 4 → R) : Fin 3 → R := ![u 2, u 2+(1-u 2)*u 3, 1]

def lightValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) (i : Fin 3) : R :=
  lightMass e u i * ray u i

theorem lightMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    lightMass e (mixedCoordinate lo hi t) i =
      ∑ c, cornerWeight t c * lightMass e (cornerCoordinate lo hi c) i := by
  fin_cases i <;>
    simp [lightMass,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring

theorem lightValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    lightValue e (mixedCoordinate lo hi t) i =
      ∑ c, cornerWeight t c * lightValue e (cornerCoordinate lo hi c) i := by
  fin_cases i <;>
    simp [lightValue,lightMass,ray,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring


def positiveProfile {R : Type*} (m : Fin 3 → R) (mean : R) : Fin 4 → R :=
  ![m 0,m 1,m 2,mean]

def pairedProfile {R : Type*} [Add R] (m : Fin 3 → R) : Fin 3 → R :=
  ![m 0+m 1,m 0+m 2,m 1+m 2]

theorem positiveProfile_mix {β : Type*} [Fintype β] {l : β → ℝ} {m : Fin 3 → ℝ}
    {M : β → Fin 3 → ℝ} {s : ℝ} {S : β → ℝ}
    (hm : ∀ i, m i=∑ k, l k*M k i) (hs : s=∑ k, l k*S k) (i : Fin 4) :
    positiveProfile m s i = ∑ k, l k*positiveProfile (M k) (S k) i := by
  fin_cases i <;> simp [positiveProfile,hm,hs]

theorem pairedProfile_mix {β : Type*} [Fintype β] {l : β → ℝ} {m : Fin 3 → ℝ}
    {M : β → Fin 3 → ℝ} (hm : ∀ i, m i=∑ k, l k*M k i) (i : Fin 3) :
    pairedProfile m i = ∑ k, l k*pairedProfile (M k) i := by
  fin_cases i <;> simp [pairedProfile,hm,mul_add,Finset.sum_add_distrib]

private theorem linear_average {β : Type*} [Fintype β] {l M F : β → ℝ} {m f a b : ℝ}
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k) :
    ∑ k, l k*(a*M k+b*F k) = a*m+b*f := by
  rw [hm,hf]
  simp only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem linear_gap_of_vertices {β I J : Type*} [Fintype β] [Fintype I] [Fintype J]
    {p gap : ℝ} {l : β → ℝ} {c a b m f : I → ℝ} {d e n g : J → ℝ}
    {M F : β → I → ℝ} {N G : β → J → ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k = 1) (hc : ∀ i, 0 ≤ c i)
    (hm : ∀ i, m i = ∑ k, l k*M k i) (hf : ∀ i, f i = ∑ k, l k*F k i)
    (hn : ∀ j, n j = ∑ k, l k*N k j) (hg : ∀ j, g j = ∑ k, l k*G k j)
    (lower : ∀ i, a i*m i+b i*f i ≤ perspective p (m i) (f i))
    (upper : ∀ j, perspective p (n j) (g j) ≤ d j*n j+e j*g j)
    (corners : ∀ k, gap ≤ (∑ i, c i*(a i*M k i+b i*F k i)) - (∑ j, (d j*N k j+e j*G k j))) :
    gap ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let A (k : β) (i : I) := c i*(a i*M k i+b i*F k i)
  let B (k : β) (j : J) := d j*N k j+e j*G k j
  have hA i : ∑ k, l k*A k i = c i*(a i*m i+b i*f i) := by
    simp only [A,← linear_average (hm i) (hf i),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hB j : ∑ k, l k*B k j = d j*n j+e j*g j := linear_average (hn j) (hg j)
  calc
    gap = ∑ k, l k*gap := by simp [← Finset.sum_mul,hl₁]
    _ ≤ ∑ k, l k*((∑ i, A k i)-(∑ j, B k j)) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (corners k) (hl k)
    _ = (∑ i, c i*(a i*m i+b i*f i))-(∑ j, (d j*n j+e j*g j)) := by
      rw [show (∑ k, l k*((∑ i, A k i)-(∑ j, B k j))) =
        (∑ k, l k*(∑ i, A k i))-(∑ k, l k*(∑ j, B k j)) by
          simp only [mul_sub,Finset.sum_sub_distrib], weighted_sum_swap l A, weighted_sum_swap l B]
      simp only [hA,hB]
    _ ≤ _ := sub_le_sub
      (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (lower i) (hc i)))
      (Finset.sum_le_sum fun j _ ↦ upper j)


theorem lightMass_total (e : ℝ) (u : Fin 4 → ℝ) : ∑ i, lightMass e u i=1 := by
  simp [lightMass,Fin.sum_univ_three]
  ring

def cubePositiveMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightMass e u) 1

def cubePositiveValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightValue e u) (∑ i, lightValue e u i)

def cubePairMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightMass e u)

def cubePairValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightValue e u)

def relativeCoeff {R : Type*} [Ring R] (c : R) : Fin 4 → R := ![1-c,1-c,1-c,1+c]

theorem cubePositiveMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 4) :
    cubePositiveMass e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePositiveMass e (cornerCoordinate lo hi k) i := by
  exact positiveProfile_mix (lightMass_mix e lo hi t) (by simp [cornerWeight_total]) i

theorem cubePositiveValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 4) :
    cubePositiveValue e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePositiveValue e (cornerCoordinate lo hi k) i := by
  apply positiveProfile_mix (lightValue_mix e lo hi t) _ i
  exact (Finset.sum_congr rfl (fun j _ ↦ lightValue_mix e lo hi t j)).trans
    (weighted_sum_swap (cornerWeight t) (fun k j ↦ lightValue e (cornerCoordinate lo hi k) j)).symm

theorem cubePairMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    cubePairMass e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePairMass e (cornerCoordinate lo hi k) i :=
  pairedProfile_mix (lightMass_mix e lo hi t) i

theorem cubePairValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    cubePairValue e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePairValue e (cornerCoordinate lo hi k) i :=
  pairedProfile_mix (lightValue_mix e lo hi t) i

private theorem average_ratio {β : Type*} [Fintype β] {l M F : β → ℝ} {m f lo hi : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k=1)
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k)
    (corners : ∀ k, 0 < M k ∧ lo*M k≤F k ∧ F k≤hi*M k) :
    0 < m ∧ lo*m≤f ∧ f≤hi*m := by
  have some : ∃ k, 0 < l k := by
    by_contra h
    push Not at h
    have zero := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) ↦ (h k).antisymm (hl k))
    simp [hl₁] at zero
  obtain ⟨k,hk⟩ := some
  constructor
  · rw [hm]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hl i) (corners i).1.le)
      ⟨k,Finset.mem_univ _,mul_pos hk (corners k).1⟩
  rw [hm,hf]
  simp only [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (corners i).2.1 (hl i)
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm hi]
    exact mul_le_mul_of_nonneg_left (corners i).2.2 (hl i)

theorem relative_coeff_total (e c : ℝ) (u : Fin 4 → ℝ) :
    ∑ i, relativeCoeff c i*cubePositiveMass e u i=2 := by
  have mass := lightMass_total e u
  rw [Fin.sum_univ_three] at mass
  simp [relativeCoeff,cubePositiveMass,positiveProfile,Fin.sum_univ_four]
  nlinarith only [mass,congrArg (fun y ↦ c*y) mass]


def NormalizedCube (e : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  (∀ k i, 0 < cubePositiveMass e (cornerCoordinate lo hi k) i ∧
    |cubePositiveValue e (cornerCoordinate lo hi k) i| ≤ cubePositiveMass e (cornerCoordinate lo hi k) i) ∧
  (∀ k j, 0 < cubePairMass e (cornerCoordinate lo hi k) j ∧
    |cubePairValue e (cornerCoordinate lo hi k) j| ≤ cubePairMass e (cornerCoordinate lo hi k) j)

private theorem normalized_average {β : Type*} [Fintype β] {l M F : β → ℝ} {m f : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k=1)
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k)
    (corners : ∀ k, 0 < M k ∧ |F k|≤M k) : 0 < m ∧ |f|≤m := by
  have h := average_ratio (lo := -1) (hi := 1) hl hl₁ hm hf fun k ↦ by
    simpa only [neg_one_mul,one_mul] using And.intro (corners k).1 (abs_le.mp (corners k).2)
  exact ⟨h.1,abs_le.mpr (by simpa only [neg_one_mul,one_mul] using h.2)⟩

private theorem normalized_cube_positive {e : ℝ} {lo hi t : Fin 4 → ℝ}
    (ht : ∀ i, t i ∈ Icc 0 1) (h : NormalizedCube e lo hi) (i : Fin 4) :
    0 < cubePositiveMass e (mixedCoordinate lo hi t) i ∧
      |cubePositiveValue e (mixedCoordinate lo hi t) i| ≤ cubePositiveMass e (mixedCoordinate lo hi t) i :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (cubePositiveMass_mix e lo hi t i) (cubePositiveValue_mix e lo hi t i) (fun k ↦ h.1 k i)

private theorem normalized_cube_pair {e : ℝ} {lo hi t : Fin 4 → ℝ}
    (ht : ∀ i, t i ∈ Icc 0 1) (h : NormalizedCube e lo hi) (j : Fin 3) :
    0 < cubePairMass e (mixedCoordinate lo hi t) j ∧
      |cubePairValue e (mixedCoordinate lo hi t) j| ≤ cubePairMass e (mixedCoordinate lo hi t) j :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (cubePairMass_mix e lo hi t j) (cubePairValue_mix e lo hi t j) (fun k ↦ h.2 k j)

noncomputable def cubeGap (p e c : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (∑ i, relativeCoeff c i*perspective p (cubePositiveMass e u i) (cubePositiveValue e u i)) -
    ∑ j, perspective p (cubePairMass e u j) (cubePairValue e u j)

def cubeAnchor {R : Type*} [Field R] (e : R) (lo hi : Fin 4 → R) (i : Fin 4) : R :=
  cubePositiveValue e (mixedCoordinate lo hi (fun _ ↦ 1/2)) i /
    cubePositiveMass e (mixedCoordinate lo hi (fun _ ↦ 1/2)) i

structure EndpointSupport (e c p gap : ℝ) (lo hi : Fin 4 → ℝ) where
  offset : Fin 4 → ℝ
  slope : Fin 4 → ℝ
  radius : Fin 4 → ℝ
  pairOffset : Fin 3 → ℝ
  pairSlope : Fin 3 → ℝ
  pairLower : Fin 3 → ℝ
  pairUpper : Fin 3 → ℝ
  offset_le : ∀ i, offset i+radius i ≤ (1-p)*|cubeAnchor e lo hi i|^p
  slope_le : ∀ i, |slope i-p*signedPower (p-1) (cubeAnchor e lo hi i)|≤radius i
  pair_lower : ∀ j, |pairLower j|^p ≤ pairOffset j+pairSlope j*pairLower j
  pair_upper : ∀ j, |pairUpper j|^p ≤ pairOffset j+pairSlope j*pairUpper j
  pair_range : ∀ k j,
    pairLower j*cubePairMass e (cornerCoordinate lo hi k) j ≤ cubePairValue e (cornerCoordinate lo hi k) j ∧
    cubePairValue e (cornerCoordinate lo hi k) j ≤ pairUpper j*cubePairMass e (cornerCoordinate lo hi k) j
  vertex_gap : ∀ k,
    gap ≤ (∑ i, relativeCoeff c i*(offset i*cubePositiveMass e (cornerCoordinate lo hi k) i+
      slope i*cubePositiveValue e (cornerCoordinate lo hi k) i)) -
      ∑ j, (pairOffset j*cubePairMass e (cornerCoordinate lo hi k) j+
        pairSlope j*cubePairValue e (cornerCoordinate lo hi k) j)

private theorem nonnegative_relativeCoeff {c : ℝ} (hc : c ∈ Icc 0 1) (i : Fin 4) :
    0 ≤ relativeCoeff c i := by
  fin_cases i <;> simp [relativeCoeff] <;> linarith [hc.1,hc.2]

theorem supported_cube_endpoint {p e c g : ℝ} {lo hi t : Fin 4 → ℝ}
    (hp : 2 < p) (hc : c ∈ Icc 0 1) (ht : ∀ i, t i ∈ Icc 0 1)
    (hn : NormalizedCube e lo hi) (h : EndpointSupport e c p g lo hi) :
    g ≤ cubeGap p e c (mixedCoordinate lo hi t) := by
  have blend := cornerWeight_nonnegative ht
  have norm := normalized_cube_positive ht hn
  have normCenter := normalized_cube_positive (t := fun _ ↦ 1/2) (fun _ ↦ by norm_num) hn
  have lower i := perspective_linear_lower hp (normCenter i).1 (norm i).1 (norm i).2
    (h.offset_le i) (h.slope_le i)
  have upper j := by
    have bound := average_ratio blend (cornerWeight_total t)
      (cubePairMass_mix e lo hi t j) (cubePairValue_mix e lo hi t j)
      (fun k ↦ ⟨(hn.2 k j).1,(h.pair_range k j).1,(h.pair_range k j).2⟩)
    exact perspective_linear_upper (by linarith : 1≤p) bound.1
      ((le_div_iff₀ bound.1).mpr bound.2.1) ((div_le_iff₀ bound.1).mpr bound.2.2)
      (h.pair_lower j) (h.pair_upper j)
  exact linear_gap_of_vertices blend (cornerWeight_total t) (nonnegative_relativeCoeff hc)
    (cubePositiveMass_mix e lo hi t) (cubePositiveValue_mix e lo hi t)
    (cubePairMass_mix e lo hi t) (cubePairValue_mix e lo hi t) lower upper h.vertex_gap

theorem supported_cube {p e c q₀ q₁ : ℝ} {lo hi t : Fin 4 → ℝ}
    (hq₀ : (27/10:ℝ)≤q₀) (hq₁ : q₀<q₁) (hp : p ∈ Icc q₀ q₁)
    (hc : c ∈ Icc 0 1) (ht : ∀ i, t i ∈ Icc 0 1) (hn : NormalizedCube e lo hi)
    (h₀ : EndpointSupport e c q₀ ((q₁-q₀)^2/50) lo hi)
    (h₁ : EndpointSupport e c q₁ ((q₁-q₀)^2/50) lo hi) :
    0 ≤ cubeGap p e c (mixedCoordinate lo hi t) := by
  have norm := normalized_cube_positive ht hn
  have normPair := normalized_cube_pair ht hn
  refine perspective_gap_of_exponents hq₀ hq₁ hp
    (fun i ↦ mul_nonneg (nonnegative_relativeCoeff hc i) (norm i).1.le) (fun j ↦ (normPair j).1.le)
    (fun i ↦ by rw [abs_div,abs_of_pos (norm i).1]; exact (div_le_one (norm i).1).2 (norm i).2)
    (fun j ↦ by rw [abs_div,abs_of_pos (normPair j).1]; exact (div_le_one (normPair j).1).2 (normPair j).2)
    (relative_coeff_total ..).le ?_ ?_
  · exact supported_cube_endpoint (by linarith) hc ht hn h₀
  · exact supported_cube_endpoint (by linarith) hc ht hn h₁


def CoveredBox (e c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ p ∈ Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
    (∀ i, u i ∈ Icc (lo i) (hi i)) → 0≤cubeGap p e c u

theorem coveredBox_of_support {e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hc : c ∈ Icc 0 1) (hInt : ∀ i, lo i<hi i) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c (27/10) (1/20000) lo hi)
    (hU : EndpointSupport e c (11/4) (1/20000) lo hi) : CoveredBox e c lo hi := by
  intro p hp u hu
  let t i := (u i-lo i)/(hi i-lo i)
  have ht : ∀ i, t i ∈ Icc 0 1 := fun i ↦ ⟨
    div_nonneg (sub_nonneg.mpr (hu i).1) (sub_nonneg.mpr (hInt i).le),
    (div_le_one (sub_pos.mpr (hInt i))).2 (sub_le_sub_right (hu i).2 _)⟩
  have same : mixedCoordinate lo hi t=u := by
    funext i
    dsimp [mixedCoordinate,t]
    field_simp [ne_of_gt (sub_pos.mpr (hInt i))]
    ring
  have gate := supported_cube (le_refl (27/10:ℝ)) (by norm_num : (27/10:ℝ)<11/4) hp hc ht h
    (by norm_num; exact hL) (by norm_num; exact hU)
  rwa [same] at gate

theorem coveredBox_split {e c midpoint : ℝ} {lo hi : Fin 4 → ℝ} (axis : Fin 4)
    (hL : CoveredBox e c lo (Function.update hi axis midpoint))
    (hU : CoveredBox e c (Function.update lo axis midpoint) hi) : CoveredBox e c lo hi := by
  intro p hp u hu
  rcases le_total (u axis) midpoint with lower | upper
  · apply hL p hp u
    intro i
    by_cases h : i=axis
    · subst i; exact ⟨(hu axis).1,by simpa using lower⟩
    · simpa [Function.update_of_ne h] using hu i
  · apply hU p hp u
    intro i
    by_cases h : i=axis
    · subst i; exact ⟨by simpa using upper,(hu axis).2⟩
    · simpa [Function.update_of_ne h] using hu i


end HlawkaDualHalfFar

end

section

/- Cyclic ratio bounds retain the Apache-2.0 attribution to Ezzeri Esa. -/
namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

end

section

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 3000000

def signCenters {E : Type*} [AddCommGroup E] (a b c : E) : Fin 4 → E :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

def ScalarBudget (q : ℝ) (w : Fin 4 → ℝ) (k : ℝ) : Prop :=
  ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ k ∧
    ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
      (∑ i, w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)) ≤
        ∑ j, α j*moment q (x j)

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable def dualGradient (q x : ℝ) : ℝ :=
  (max x 0)^(q-1)-(max (-x) 0)^(q-1)

private theorem dualGradient_of_nonneg {q x : ℝ} (hq : 1 < q) (hx : 0 ≤ x) :
    dualGradient q x = x^(q-1) := by
  simp [dualGradient,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem dualGradient_of_nonpos {q x : ℝ} (hq : 1 < q) (hx : x ≤ 0) :
    dualGradient q x = -(-x)^(q-1) := by
  simp [dualGradient,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem continuous_dualGradient {q : ℝ} (hq : 1 < q) :
    Continuous (dualGradient q) := by
  unfold dualGradient
  exact ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (sub_pos.mpr hq).le)).sub
    ((continuous_id.neg.max continuous_const).rpow_const
      (fun _ => Or.inr (sub_pos.mpr hq).le))

private theorem dualGradient_mul {q x : ℝ} (hq : 1 < q) :
    dualGradient q x*x = moment q x := by
  have he : q-1+1 ≠ 0 := by linarith only [hq]
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx, moment,abs_of_nonneg hx,
      ← Real.rpow_add_one' hx he,sub_add_cancel]
  · rw [dualGradient_of_nonpos hq hx.le, moment,abs_of_neg hx]
    calc
      _ = (-x)^(q-1)*(-x) := by ring
      _ = _ := by rw [← Real.rpow_add_one' (neg_nonneg.mpr hx.le) he,sub_add_cancel]

private theorem abs_dualGradient {q x : ℝ} (hq : 1 < q) :
    |dualGradient q x| = |x|^(q-1) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx,abs_of_nonneg hx,
      abs_of_nonneg (Real.rpow_nonneg hx _)]
  · rw [dualGradient_of_nonpos hq hx.le,abs_neg,abs_of_neg hx,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx.le) _)]

private theorem balancing_center {q : ℝ} (hq : 1 < q) (w c : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ h : ℝ, ∑ i, w i*dualGradient q ((c i-h)/2) = 0 := by
  let l := min (min (c 0) (c 1)) (min (c 2) (c 3))
  let u := max (max (c 0) (c 1)) (max (c 2) (c 3))
  have hl (i : Fin 4) : l ≤ c i := by fin_cases i <;> simp [l]
  have hu (i : Fin 4) : c i ≤ u := by fin_cases i <;> simp [u]
  let g (h : ℝ) := ∑ i, w i*dualGradient q ((c i-h)/2)
  have hc : Continuous g := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_dualGradient hq).comp
      ((continuous_const.sub continuous_id).div_const 2))
  have hgL : 0 ≤ g l := Finset.sum_nonneg fun i _ => by
    have hi : 0 ≤ (c i-l)/2 := by linarith only [hl i]
    rw [dualGradient_of_nonneg hq hi]
    exact mul_nonneg (hw i) (Real.rpow_nonneg hi _)
  have hgU : g u ≤ 0 := Finset.sum_nonpos fun i _ => by
    have hi : (c i-u)/2 ≤ 0 := by linarith only [hu i]
    rw [dualGradient_of_nonpos hq hi]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) (neg_nonpos.mpr
      (Real.rpow_nonneg (neg_nonneg.mpr hi) _))
  have hz := intermediate_value_Icc' ((hl 0).trans (hu 0)) hc.continuousOn
    (show (0:ℝ) ∈ Icc (g u) (g l) from ⟨hgU,hgL⟩)
  obtain ⟨h,_,hh⟩ := hz
  exact ⟨h,hh⟩

/-- The scalar moment inequality on the zero-sum subspace gives a translation budget. -/
theorem scalar_budget_of_primal_moment {p q k : ℝ} (hpq : p.HolderConjugate q)
    (w : Fin 4 → ℝ) (α : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (hα : ∀ j, 0 < α j) (hs : ∑ j, α j ≤ k)
    (hprimal : ∀ f : Fin 4 → ℝ, f 0+f 1+f 2+f 3=0 →
      (∑ j, (α j)^(1-p)*moment p (![f 0+f 1,f 0+f 2,f 0+f 3] j)) ≤
        ∑ i, (w i)^(1-p)*moment p (f i)) :
    ScalarBudget q w k := by
  refine ⟨α,fun j => (hα j).le,hs,?_⟩
  intro x
  let c := signCenters (x 0) (x 1) (x 2)
  have hq := hpq.symm.lt
  obtain ⟨h,hzero⟩ := balancing_center hq w c (fun i => (hw i).le)
  refine ⟨h,?_⟩
  let d (i : Fin 4) := (c i-h)/2
  let f (i : Fin 4) := w i*dualGradient q (d i)
  let y : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 0+f 3]
  let U := ∑ i, w i*moment q (d i)
  let W := ∑ j, α j*moment q (x j)
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hα i).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hf : f 0+f 1+f 2+f 3=0 := by simpa only [Fin.sum_univ_four] using hzero
  have hf_power (i : Fin 4) : (w i)^(1-p)*moment p (f i) = w i*moment q (d i) := by
    unfold f moment
    rw [abs_mul,abs_of_pos (hw i),abs_dualGradient hq,Real.mul_rpow (hw i).le
      (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _),
      hpq.symm.sub_one_mul_conj,← mul_assoc,← Real.rpow_add (hw i)]
    ring_nf
    rw [Real.rpow_one,mul_comm]
  have hUY : (∑ j, (α j)^(1-p)*moment p (y j)) ≤ U := by
    have hp := hprimal f hf
    simpa only [y,U,hf_power] using hp
  have hPair : U = ∑ j, x j*y j := by
    have hterm (i : Fin 4) : w i*moment q (d i) = d i*f i := by
      rw [← dualGradient_mul hq]
      dsimp only [f]
      ring
    simp_rw [U,hterm]
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    change
      ((x 0+x 1+x 2-h)/2)*f 0+((x 0-x 1-x 2-h)/2)*f 1+
        ((-x 0+x 1-x 2-h)/2)*f 2+((-x 0-x 1+x 2-h)/2)*f 3 =
        x 0*(f 0+f 1)+x 1*(f 0+f 2)+x 2*(f 0+f 3)
    linear_combination (-(x 0+x 1+x 2+h)/2)*hf
  let a (j : Fin 3) := (α j)^(1/q)*x j
  let b (j : Fin 3) := (α j)^(-(1/q))*y j
  have hpq' : (-(1/q))*p = 1-p := by
    rw [neg_mul, one_div,inv_mul_eq_div,hpq.div_conj_eq_sub_one]
    ring
  have hprod (j : Fin 3) : a j*b j=x j*y j := by
    dsimp only [a,b]
    calc
      _ = ((α j)^(1/q)*(α j)^(-(1/q)))*(x j*y j) := by ring
      _ = _ := by rw [← Real.rpow_add (hα j),add_neg_cancel,Real.rpow_zero,one_mul]
  have ha (j : Fin 3) : |a j|^q=α j*moment q (x j) := by
    dsimp only [a,moment]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hα j).le _),
      Real.mul_rpow (Real.rpow_nonneg (hα j).le _) (abs_nonneg _),
      ← Real.rpow_mul (hα j).le,one_div_mul_cancel (ne_of_gt (zero_lt_one.trans hq)),
      Real.rpow_one]
  have hb (j : Fin 3) : |b j|^p=(α j)^(1-p)*moment p (y j) := by
    dsimp only [b,moment]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hα j).le _),
      Real.mul_rpow (Real.rpow_nonneg (hα j).le _) (abs_nonneg _),
      ← Real.rpow_mul (hα j).le,hpq']
  have hUV : U ≤ W^(1/q)*U^(1/p) := by
    have hh := Real.inner_le_Lp_mul_Lq Finset.univ a b hpq.symm
    simp_rw [hprod,ha,hb,← hPair] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
        mul_nonneg (Real.rpow_nonneg (hα i).le _) (Real.rpow_nonneg (abs_nonneg _) _))
        hUY (one_div_nonneg.mpr (zero_lt_one.trans hpq.lt).le)) (Real.rpow_nonneg hW _))
  change U ≤ W
  rcases hU.eq_or_lt with h | h
  · rwa [← h]
  · have hpow : U^(1/q)*U^(1/p) = U := by
      rw [← Real.rpow_add h,one_div,one_div,add_comm,
        hpq.inv_add_inv_eq_one,Real.rpow_one]
    have hcomp := hpow.le.trans hUV
    have hl := le_of_mul_le_mul_right hcomp (Real.rpow_pos_of_pos h (1/p))
    exact (Real.rpow_le_rpow_iff hU hW (by positivity : 0 < 1/q)).mp hl


end HlawkaSchatten.Threshold

end

section

open HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaDualHalfTiltedUnit

set_option autoImplicit false

noncomputable def lightCoeff (γ w a : ℝ) : ℝ :=
  (1-a)/2+(1-2*w)*γ*(a-1/3)

def TiltMoment (p γ w : ℝ) (a z : Fin 3→ℝ) : Prop :=
  let mean := ∑ j, a j*z j
  (∑ j, (lightCoeff γ w (a j))^(1-p)*|mean-a j*z j|^p) ≤
    w^(1-p)*|mean|^p+(∑ j, ((1-w)*a j)^(1-p)*|a j*z j|^p)

theorem lightCoeff_total (γ w : ℝ) (a : Fin 3→ℝ) (ha : ∑ j,a j=1) :
    ∑ j,lightCoeff γ w (a j)=1 := by
  rw [Fin.sum_univ_three] at ha ⊢
  unfold lightCoeff
  linear_combination (-(1:ℝ)/2+(1-2*w)*γ)*ha

theorem lightCoeff_pos_of_le_four_fifths {γ w a : ℝ}
    (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hW : (23/50:ℝ)≤w) (hHalf : w≤1/2)
    (ha : 0≤a) (ha₁ : a≤4/5) : 0<lightCoeff γ w a := by
  have e₀ : 0≤1-2*w := by linarith only [hHalf]
  have e₁ : 1-2*w≤(2/25:ℝ) := by linarith only [hW]
  have upper := mul_le_mul e₁ hγ₁ hγ (by norm_num : (0:ℝ)≤2/25)
  have base := mul_nonneg (mul_nonneg e₀ hγ) ha
  unfold lightCoeff
  nlinarith only [ha₁,upper,base]

theorem lightCoeff_pos {γ w a : ℝ}
    (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hW : (23/50:ℝ)≤w) (hHalf : w≤1/2)
    (ha : 0≤a) (ha₁ : a≤37/50) : 0<lightCoeff γ w a :=
  lightCoeff_pos_of_le_four_fifths hγ hγ₁ hW hHalf ha (ha₁.trans (by norm_num))

theorem tiltMoment_of_unit {p γ w : ℝ} {a : Fin 3→ℝ}
    (h : ∀ z : Fin 3→ℝ, (∀ i, |z i|≤1) → TiltMoment p γ w a z)
    (z : Fin 3→ℝ) : TiltMoment p γ w a z := by
  let R := 1+∑ i, |z i|
  have hR : 0<R := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i))
  let v := fun i ↦ z i/R
  have hv (i : Fin 3) : |v i|≤1 := by
    change |z i/R|≤1
    rw [abs_div,abs_of_pos hR]
    apply (div_le_one hR).2
    have hsum := Finset.single_le_sum (f := fun j : Fin 3 ↦ |z j|)
      (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
    dsimp only [R]
    linarith only [hsum]
  have raw := h v hv
  let m := ∑ j, a j*v j
  have hval (i : Fin 3) : a i*z i=R*(a i*v i) := by
    dsimp only [v]
    field_simp [hR.ne']
  have hm : (∑ j, a j*z j)=R*m := by
    calc
      _ = ∑ j, R*(a j*v j) := Finset.sum_congr rfl (fun j _ ↦ hval j)
      _ = R*m := (Finset.mul_sum _ _ _).symm
  have power (x : ℝ) : |R*x|^p=R^p*|x|^p := by
    rw [abs_mul,abs_of_pos hR,Real.mul_rpow hR.le (abs_nonneg x)]
  change (∑ j, (lightCoeff γ w (a j))^(1-p)*|m-a j*v j|^p) ≤
    w^(1-p)*|m|^p+(∑ j, ((1-w)*a j)^(1-p)*|a j*v j|^p) at raw
  unfold TiltMoment
  rw [hm]
  simp_rw [hval,← mul_sub,power,mul_left_comm _ (R^p),← Finset.mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left raw (Real.rpow_nonneg hR.le p)

theorem scalar_budget_of_tilted_unit_min_tenth {p γ cap : ℝ} (hp : 1<p)
    (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hCap : 1≤cap)
    (w : Fin 4→ℝ) (hw : ∀ i, 0<w i) (mass : ∑ i,w i=1)
    (hW : (23/50:ℝ)≤w 0) (hHalf : w 0≤1/2)
    (hLight : ∀ j : Fin 3, (1/10:ℝ)≤w j.succ/(1-w 0))
    (hRaw : ∀ z : Fin 3→ℝ, (∀ i, |z i|≤1) →
      TiltMoment p γ (w 0) (fun j ↦ w j.succ/(1-w 0)) z) :
    ScalarBudget (p/(p-1)) w cap := by
  let U := 1-w 0
  let a : Fin 3→ℝ := fun j ↦ w j.succ/U
  let α : Fin 3→ℝ := fun j ↦ lightCoeff γ (w 0) (a j)
  have hU : 0<U := by dsimp only [U]; linarith only [hHalf]
  have ha (j : Fin 3) : 0<a j := div_pos (hw j.succ) hU
  have hOrig : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using mass
  have hRow (j : Fin 3) : U*a j=w j.succ := by
    dsimp only [a]
    field_simp [hU.ne']
  have hMass : ∑ j,a j=1 := by
    rw [Fin.sum_univ_three]
    change w 1/U+w 2/U+w 3/U=1
    field_simp [hU.ne']
    dsimp only [U]
    linarith only [hOrig]
  have upper (j : Fin 3) : a j≤4/5 := by
    have m := hMass
    rw [Fin.sum_univ_three] at m
    have l (i : Fin 3) : (1/10:ℝ)≤a i := hLight i
    fin_cases j
    · change a 0≤4/5
      linarith only [m,l 1,l 2]
    · change a 1≤4/5
      linarith only [m,l 0,l 2]
    · change a 2≤4/5
      linarith only [m,l 0,l 1]
  have hα (j : Fin 3) : 0<α j := lightCoeff_pos_of_le_four_fifths hγ hγ₁ hW hHalf (ha j).le (upper j)
  have alpha_sum : ∑ j,α j=1 := lightCoeff_total γ (w 0) a hMass
  have hpq : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  refine scalar_budget_of_primal_moment hpq w α hw hα (alpha_sum.le.trans hCap) ?_
  intro f hSum
  let z : Fin 3→ℝ := fun j ↦ f j.succ/a j
  have hValid : TiltMoment p γ (w 0) a z := tiltMoment_of_unit hRaw z
  have value (j : Fin 3) : a j*z j=f j.succ := by dsimp only [z]; field_simp [(ha j).ne']
  have mean : (∑ j, a j*z j)= - f 0 := by
    simp_rw [value]
    rw [Fin.sum_univ_three]
    change f 1+f 2+f 3= - f 0
    linarith only [hSum]
  have pair (j : Fin 3) : |(-f 0)-f j.succ|=|f 0+f j.succ| := by
    rw [show (-f 0)-f j.succ=-(f 0+f j.succ) by ring,abs_neg]
  change (∑ j, (α j)^(1-p)*|(∑ i, a i*z i)-a j*z j|^p) ≤
    (w 0)^(1-p)*|(∑ i, a i*z i)|^p+(∑ j, (U*a j)^(1-p)*|a j*z j|^p) at hValid
  rw [mean,abs_neg] at hValid
  simp_rw [value,pair] at hValid
  change (∑ j, (α j)^(1-p)*|f 0+f j.succ|^p) ≤
    (w 0)^(1-p)*|f 0|^p+(∑ j, (U*a j)^(1-p)*|f j.succ|^p) at hValid
  simp_rw [hRow] at hValid
  simpa only [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,add_assoc,moment,
    show Fin.succ (0:Fin 3)=(1:Fin 4) by decide,
    show Fin.succ (1:Fin 3)=(2:Fin 4) by decide,
    show Fin.succ (2:Fin 3)=(3:Fin 4) by decide] using hValid

theorem scalar_budget_of_tilted_unit {p γ cap : ℝ} (hp : 1<p)
    (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hCap : 1≤cap)
    (w : Fin 4→ℝ) (hw : ∀ i, 0<w i) (mass : ∑ i,w i=1)
    (hW : (23/50:ℝ)≤w 0) (hHalf : w 0≤1/2)
    (hLight : ∀ j : Fin 3, (13/100:ℝ)≤w j.succ/(1-w 0))
    (hRaw : ∀ z : Fin 3→ℝ, (∀ i, |z i|≤1) →
      TiltMoment p γ (w 0) (fun j ↦ w j.succ/(1-w 0)) z) :
    ScalarBudget (p/(p-1)) w cap :=
  scalar_budget_of_tilted_unit_min_tenth hp hγ hγ₁ hCap w hw mass hW hHalf
    (fun j ↦ (by norm_num : (1/10:ℝ)≤13/100).trans (hLight j)) hRaw


end HlawkaDualHalfTiltedUnit

end

section

open Set HlawkaDualHalfFar HlawkaDualHalfTiltedUnit
open scoped BigOperators

namespace HlawkaDualHalfTiltedTensor

set_option autoImplicit false
set_option maxHeartbeats 3000000

def masses {R : Type*} [Ring R] (face : Fin 3) (η : R) (u : Fin 4→R) : Fin 3→R :=
  let a := η+(1-3*η)*u 1
  let b := η+(1-3*η)*(1-u 1)
  if face=0 then ![η,a,b] else if face=1 then ![a,η,b] else ![a,b,η]

def value {R : Type*} [Ring R] (face : Fin 3) (η : R) (u : Fin 4→R) (j : Fin 3) : R :=
  masses face η u j * ray u j

def meanValue {R : Type*} [Ring R] (face : Fin 3) (η : R) (u : Fin 4→R) : R :=
  ∑ j,value face η u j

def rowMass {R : Type*} [Ring R] (face : Fin 3) (η : R) (u : Fin 4→R) : Fin 4→R :=
  ![u 0,(1-u 0)*masses face η u 0,(1-u 0)*masses face η u 1,(1-u 0)*masses face η u 2]

def rowValue {R : Type*} [Field R] (face : Fin 3) (η : R) (u : Fin 4→R) : Fin 4→R :=
  ![(-1/4)*meanValue face η u,(1/4)*value face η u 0,(1/4)*value face η u 1,(1/4)*value face η u 2]

def pairMass {R : Type*} [Field R] (face : Fin 3) (η γ : R) (u : Fin 4→R) (j : Fin 3) : R :=
  let a := masses face η u j
  2*((1-a)/2+(1-2*u 0)*γ*(a-1/3))

def pairValue {R : Type*} [Field R] (face : Fin 3) (η : R) (u : Fin 4→R) (j : Fin 3) : R :=
  (1/2)*(meanValue face η u-value face η u j)

noncomputable def gap (p : ℝ) (face : Fin 3) (η γ : ℝ) (u : Fin 4→ℝ) : ℝ :=
  (∑ i,2*perspective p (rowMass face η u i) (rowValue face η u i))-
    ∑ j,perspective p (pairMass face η γ u j) (pairValue face η u j)
end HlawkaDualHalfTiltedTensor

end

section

open Set HlawkaDualHalfTiltedUnit
open scoped BigOperators

namespace HlawkaDualHalfTiltedOrder

set_option autoImplicit false

theorem tiltMoment_perm {p γ w : ℝ} (σ : Equiv.Perm (Fin 3)) (a z : Fin 3→ℝ) :
    TiltMoment p γ w (a ∘ σ) (z ∘ σ) ↔ TiltMoment p γ w a z := by
  have mean : (∑ i, (a ∘ σ) i*(z ∘ σ) i)=∑ i,a i*z i :=
    Equiv.sum_comp σ (fun i ↦ a i*z i)
  change ((∑ i, (lightCoeff γ w ((a ∘ σ) i))^(1-p)*
      |(∑ j, (a ∘ σ) j*(z ∘ σ) j)-(a ∘ σ) i*(z ∘ σ) i|^p) ≤
      w^(1-p)*|(∑ j, (a ∘ σ) j*(z ∘ σ) j)|^p+
        ∑ i, ((1-w)*(a ∘ σ) i)^(1-p)*|(a ∘ σ) i*(z ∘ σ) i|^p) ↔ _
  rw [mean]
  unfold TiltMoment
  have pairs := Equiv.sum_comp σ (fun i ↦
    (lightCoeff γ w (a i))^(1-p)*|(∑ j, a j*z j)-a i*z i|^p)
  have rows := Equiv.sum_comp σ (fun i ↦ ((1-w)*a i)^(1-p)*|a i*z i|^p)
  change ((∑ i, (lightCoeff γ w (a (σ i)))^(1-p)*
      |(∑ j, a j*z j)-a (σ i)*z (σ i)|^p) ≤
      w^(1-p)*|(∑ j, a j*z j)|^p+∑ i, ((1-w)*a (σ i))^(1-p)*|a (σ i)*z (σ i)|^p) ↔ _
  rw [pairs,rows]

theorem tiltMoment_scale {p γ w s : ℝ} {a z : Fin 3→ℝ} (h : TiltMoment p γ w a z) :
    TiltMoment p γ w a (fun j ↦ s*z j) := by
  let m := ∑ j, a j*z j
  have val (j : Fin 3) : a j*(s*z j)=s*(a j*z j) := by ring
  have mean : (∑ j, a j*(s*z j))=s*m := by
    calc
      _ = ∑ j, s*(a j*z j) := Finset.sum_congr rfl (fun j _ ↦ val j)
      _ = s*m := (Finset.mul_sum _ _ _).symm
  have power (y : ℝ) : |s*y|^p=|s|^p*|y|^p := by
    rw [abs_mul,Real.mul_rpow (abs_nonneg s) (abs_nonneg y)]
  change (∑ j, (lightCoeff γ w (a j))^(1-p)*|m-a j*z j|^p) ≤
    w^(1-p)*|m|^p+(∑ j,((1-w)*a j)^(1-p)*|a j*z j|^p) at h
  unfold TiltMoment
  rw [mean]
  simp_rw [val,← mul_sub,power,mul_left_comm _ (|s|^p),← Finset.mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg s) p)

theorem tiltMoment_of_ordered {p γ w η : ℝ} (hp : 0<p)
    (gate : ∀ (a : Fin 3→ℝ) (x y : ℝ),
      (∀ i,η≤a i) → (∑ i,a i=1) → -1≤x → x≤y → y≤1 → TiltMoment p γ w a ![x,y,1])
    (a z : Fin 3→ℝ) (ha : ∀ i,η≤a i) (mass : ∑ i,a i=1) : TiltMoment p γ w a z := by
  obtain ⟨k, _, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i ↦ |z i|) Finset.univ_nonempty
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 2 k
  let u := a ∘ σ
  let v := z ∘ σ
  have uMass : ∑ i,u i=1 := (Equiv.sum_comp σ a).trans mass
  have hσ : σ 2=k := Equiv.swap_apply_left _ _
  have largest (j : Fin 3) : |v j|≤ |v 2| := by
    change |z (σ j)|≤ |z (σ 2)|
    rw [hσ]
    exact hMax _ (Finset.mem_univ _)
  apply (tiltMoment_perm σ a z).mp
  change TiltMoment p γ w u v
  by_cases hZero : v 2=0
  · have allZero (j : Fin 3) : v j=0 := by
      have h := largest j
      rw [hZero,abs_zero] at h
      exact abs_eq_zero.mp (h.antisymm (abs_nonneg _))
    simp [TiltMoment,allZero,Real.zero_rpow hp.ne']
  let x := v 0/v 2
  let y := v 1/v 2
  have abs_bound (j : Fin 3) : |v j/v 2|≤1 := by
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hZero)).2 (largest j)
  have hx := abs_le.mp (abs_bound 0)
  have hy := abs_le.mp (abs_bound 1)
  have hV : TiltMoment p γ w u ![x,y,1] := by
    rcases le_total x y with order | order
    · exact gate u x y (fun j ↦ ha (σ j)) uMass hx.1 order hy.2
    · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have perm : (![x,y,1] : Fin 3→ℝ) ∘ τ = ![y,x,1] := by
        funext j
        fin_cases j <;> norm_num [Function.comp_apply,τ,Equiv.swap_apply_def]
      apply (tiltMoment_perm τ u ![x,y,1]).mp
      rw [perm]
      exact gate (u ∘ τ) y x (fun j ↦ ha (σ (τ j)))
        ((Equiv.sum_comp τ u).trans uMass) hy.1 order hx.2
  have scale : (fun j : Fin 3 ↦ v 2*(![x,y,1] : Fin 3→ℝ) j)=v := by
    funext j
    fin_cases j
    · change v 2*(v 0/v 2)=v 0
      field_simp [hZero]
    · change v 2*(v 1/v 2)=v 1
      field_simp [hZero]
    · exact mul_one _
  simpa only [scale] using tiltMoment_scale (s := v 2) hV


end HlawkaDualHalfTiltedOrder

end

section

open HlawkaDualHalfTiltedUnit HlawkaDualHalfFar
open scoped BigOperators

namespace HlawkaDualHalfTiltedMix

set_option autoImplicit false

private theorem upper_mass {a : Fin 3→ℝ} (floor : ∀ i, (1/10:ℝ)≤a i)
    (total : ∑ i,a i=1) (i : Fin 3) : a i≤4/5 := by
  rw [Fin.sum_univ_three] at total
  fin_cases i
  · change a 0≤4/5
    linarith only [total,floor 1,floor 2]
  · change a 1≤4/5
    linarith only [total,floor 0,floor 2]
  · change a 2≤4/5
    linarith only [total,floor 0,floor 1]

private theorem as_perspective {p m n : ℝ} (hm : 0<m) :
    m^(1-p)*|n|^p=perspective p m n := by
  unfold perspective
  rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le,Real.rpow_sub hm,Real.rpow_one]
  ring

private theorem row_factor {p U a z : ℝ} (hU : 0<U) (ha : 0<a) :
    (U*a)^(1-p)*|a*z|^p=U^(1-p)*(a*|z|^p) := by
  rw [Real.mul_rpow hU.le ha.le,abs_mul,abs_of_pos ha,Real.mul_rpow ha.le (abs_nonneg z)]
  calc
    _ = U^(1-p)*(a^(1-p)*a^p)*(|z|^p) := by ring
    _ = _ := by rw [← Real.rpow_add ha,show 1-p+p=1 by ring,Real.rpow_one,mul_assoc]

theorem perspective_two {p l r m n f g : ℝ} (hp : 1≤p) (hl : 0≤l) (hr : 0≤r)
    (hMix : l+r=1) (hm : 0<m) (hn : 0<n) :
    perspective p (l*m+r*n) (l*f+r*g)≤l*perspective p m f+r*perspective p n g := by
  have hWeight (i : Fin 2) : 0≤(![l,r] : Fin 2→ℝ) i := by fin_cases i <;> assumption
  have hMass (i : Fin 2) : 0<(![m,n] : Fin 2→ℝ) i := by fin_cases i <;> assumption
  have hPos : 0<l*m+r*n := by
    rcases hl.eq_or_lt with h|h
    · have hR : r=1 := by linarith only [h,hMix]
      simpa only [← h,hR,zero_mul,one_mul,zero_add] using hn
    · exact add_pos_of_pos_of_nonneg (mul_pos h hm) (mul_nonneg hr hn.le)
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    perspective_jensen (l := ![l,r]) (m := ![m,n]) (f := ![f,g]) hp hWeight hMass hPos
      (by simp [Fin.sum_univ_two])

/-- Mixing light masses preserves a tilted moment bound when their ray means agree. -/
theorem tiltMoment_mix_min_tenth {p γ w l r : ℝ} (hp : 1≤p) (hγ : 0≤γ) (hγ₁ : γ≤1/3)
    (hW : (23/50:ℝ)≤w) (hHalf : w≤1/2) (hl : 0≤l) (hr : 0≤r) (hMix : l+r=1)
    {a b z : Fin 3→ℝ} (ha : ∀ i,(1/10:ℝ)≤a i) (hb : ∀ i,(1/10:ℝ)≤b i)
    (haMass : ∑ i,a i=1) (hbMass : ∑ i,b i=1)
    (hMean : (∑ i,a i*z i)=∑ i,b i*z i)
    (left : TiltMoment p γ w a z) (right : TiltMoment p γ w b z) :
    TiltMoment p γ w (fun i ↦ l*a i+r*b i) z := by
  let u := fun i ↦ l*a i+r*b i
  let m := ∑ i,a i*z i
  have hu (i : Fin 3) : (1/10:ℝ)≤u i := by
    dsimp [u]
    nlinarith only [hMix,mul_le_mul_of_nonneg_left (ha i) hl,mul_le_mul_of_nonneg_left (hb i) hr]
  have huMass : ∑ i,u i=1 := by simp only [u,Finset.sum_add_distrib,← Finset.mul_sum,haMass,hbMass,mul_one,hMix]
  have huMean : (∑ i,u i*z i)=m := by
    calc
      _ = ∑ i, (l*(a i*z i)+r*(b i*z i)) := Finset.sum_congr rfl (fun i _ ↦ by dsimp only [u]; ring)
      _ = l*m+r*m := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← hMean]
      _ = _ := by rw [← add_mul,hMix,one_mul]
  have coeff (v : Fin 3→ℝ) (hv : ∀ i,(1/10:ℝ)≤v i) (mass : ∑ i,v i=1) (i : Fin 3) :
      0<lightCoeff γ w (v i) :=
    lightCoeff_pos_of_le_four_fifths hγ hγ₁ hW hHalf (by linarith only [hv i]) (upper_mass hv mass i)
  let paired (v : Fin 3→ℝ) := ∑ i,perspective p (lightCoeff γ w (v i)) (m-v i*z i)
  let rows (v : Fin 3→ℝ) := ∑ i,v i*|z i|^p
  let B := w^(1-p)*|m|^p
  let d := (1-w)^(1-p)
  have hU : 0<1-w := by linarith only [hHalf]
  have expand (v : Fin 3→ℝ) (hv : ∀ i,(1/10:ℝ)≤v i) (mass : ∑ i,v i=1)
      (mean : (∑ i,v i*z i)=m) : TiltMoment p γ w v z ↔ paired v≤B+d*rows v := by
    change ((∑ i,(lightCoeff γ w (v i))^(1-p)*|(∑ j,v j*z j)-v i*z i|^p)≤
      w^(1-p)*|(∑ j,v j*z j)|^p+(∑ i,((1-w)*v i)^(1-p)*|v i*z i|^p)) ↔ _
    rw [mean]
    have hPair (i : Fin 3) : (lightCoeff γ w (v i))^(1-p)*|m-v i*z i|^p=
        perspective p (lightCoeff γ w (v i)) (m-v i*z i) := as_perspective (coeff v hv mass i)
    have hRow (i : Fin 3) : ((1-w)*v i)^(1-p)*|v i*z i|^p=d*(v i*|z i|^p) :=
      row_factor hU (by linarith only [hv i])
    simp only [hPair,hRow,← Finset.mul_sum,paired,B,rows]
  have pairMix (i : Fin 3) : perspective p (lightCoeff γ w (u i)) (m-u i*z i) ≤
      l*perspective p (lightCoeff γ w (a i)) (m-a i*z i)+
        r*perspective p (lightCoeff γ w (b i)) (m-b i*z i) := by
    have mass : lightCoeff γ w (u i)=l*lightCoeff γ w (a i)+r*lightCoeff γ w (b i) := by
      dsimp [u,lightCoeff]
      linear_combination (-((1:ℝ)/2-(1-2*w)*γ/3))*hMix
    have value : m-u i*z i=l*(m-a i*z i)+r*(m-b i*z i) := by
      dsimp only [u]
      linear_combination -m*hMix
    rw [mass,value]
    exact perspective_two hp hl hr hMix (coeff a ha haMass i) (coeff b hb hbMass i)
  have hPair : paired u≤l*paired a+r*paired b := by
    unfold paired
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ pairMix i
  have hRows : rows u=l*rows a+r*rows b := by
    simp only [rows,u,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  apply (expand u hu huMass huMean).2
  calc
    _ ≤ l*paired a+r*paired b := hPair
    _ ≤ l*(B+d*rows a)+r*(B+d*rows b) :=
      add_le_add (mul_le_mul_of_nonneg_left ((expand a ha haMass rfl).1 left) hl)
        (mul_le_mul_of_nonneg_left ((expand b hb hbMass hMean.symm).1 right) hr)
    _ = _ := by rw [hRows]; linear_combination B*hMix


theorem tiltMoment_mix {p γ w l r : ℝ} (hp : 1≤p) (hγ : 0≤γ) (hγ₁ : γ≤1/3)
    (hW : (23/50:ℝ)≤w) (hHalf : w≤1/2) (hl : 0≤l) (hr : 0≤r) (hMix : l+r=1)
    {a b z : Fin 3→ℝ} (ha : ∀ i,(13/100:ℝ)≤a i) (hb : ∀ i,(13/100:ℝ)≤b i)
    (haMass : ∑ i,a i=1) (hbMass : ∑ i,b i=1)
    (hMean : (∑ i,a i*z i)=∑ i,b i*z i)
    (left : TiltMoment p γ w a z) (right : TiltMoment p γ w b z) :
    TiltMoment p γ w (fun i ↦ l*a i+r*b i) z :=
  tiltMoment_mix_min_tenth hp hγ hγ₁ hW hHalf hl hr hMix
    (fun i ↦ (by norm_num : (1/10:ℝ)≤13/100).trans (ha i))
    (fun i ↦ (by norm_num : (1/10:ℝ)≤13/100).trans (hb i)) haMass hbMass hMean left right

private theorem upper_endpoint {A B r s : ℝ} (hA : 0<A) (hB : 0<B) (hr : 0≤r) (hs : 0≤s)
    (hn : 0<r+s) : ∃ k : ℝ, 0<k ∧ k*r≤A ∧ k*s≤B ∧ (k*r=A ∨ k*s=B) := by
  rcases le_total (r*B) (s*A) with h|h
  · have hs' : 0<s := by
      by_contra! hzero
      have hz := hs.antisymm hzero
      have hR : 0<r := by linarith only [hn,hz]
      rw [← hz,zero_mul] at h
      exact (not_le_of_gt (mul_pos hR hB)) h
    have e : (B/s)*s=B := by field_simp
    have h' : (B/s)*r≤A := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hs').2 (by nlinarith only [h])
    exact ⟨B/s,div_pos hB hs',h',e.le,Or.inr e⟩
  · have hr' : 0<r := by
      by_contra! hzero
      have hz := hr.antisymm hzero
      have hS : 0<s := by linarith only [hn,hz]
      rw [← hz,zero_mul] at h
      exact (not_le_of_gt (mul_pos hS hA)) h
    have e : (A/r)*r=A := by field_simp
    have h' : (A/r)*s≤B := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hr').2 (by nlinarith only [h])
    exact ⟨A/r,div_pos hA hr',e.le,h',Or.inl e⟩

theorem of_eta_weight_faces {η x y z : ℝ} (Moment : (Fin 3→ℝ)→Prop)
    (hxy : x≤y) (hyz : y≤z)
    (mix : ∀ {l r : ℝ} {a b : Fin 3→ℝ}, 0≤l → 0≤r → l+r=1 →
      (∀ i,η≤a i) → (∀ i,η≤b i) → (∑ i,a i=1) → (∑ i,b i=1) →
      (∑ i,a i*(![x,y,z] : Fin 3→ℝ) i)=(∑ i,b i*(![x,y,z] : Fin 3→ℝ) i) →
      Moment a → Moment b → Moment (fun i ↦ l*a i+r*b i))
    (face : ∀ a b d : ℝ, η≤a → η≤b → η≤d → a+b+d=1 →
      (a=η ∨ b=η ∨ d=η) → Moment ![a,b,d])
    {a b d : ℝ} (ha : η≤a) (hb : η≤b) (hd : η≤d)
    (mass : a+b+d=1) : Moment ![a,b,d] := by
  by_cases edge : a=η ∨ b=η ∨ d=η
  · exact face a b d ha hb hd mass edge
  have ha' : 0<a-η := sub_pos.mpr (lt_of_le_of_ne ha (fun h ↦ edge (Or.inl h.symm)))
  have hb' : 0<b-η := sub_pos.mpr (lt_of_le_of_ne hb (fun h ↦ edge (Or.inr (Or.inl h.symm))))
  have hd' : 0<d-η := sub_pos.mpr (lt_of_le_of_ne hd (fun h ↦ edge (Or.inr (Or.inr h.symm))))
  let r := if x=z then 1 else z-y
  let s := if x=z then 1 else y-x
  have hr : 0≤r := by by_cases hx : x=z <;> simp [r,hx,sub_nonneg.mpr hyz]
  have hs : 0≤s := by by_cases hx : x=z <;> simp [s,hx,sub_nonneg.mpr hxy]
  have hn : 0<r+s := by
    by_cases hx : x=z
    · norm_num [r,s,hx]
    · simp only [r,s,if_neg hx]
      have hlt := lt_of_le_of_ne (hxy.trans hyz) hx
      linarith only [hlt]
  have drift : r*x-(r+s)*y+s*z=0 := by
    by_cases hx : x=z
    · have hy : y=z := hyz.antisymm (hx ▸ hxy)
      simp [r,s,hx,hy] <;> ring
    · simp only [r,s,if_neg hx]
      ring
  let L := (b-η)/(r+s)
  have hL : 0<L := div_pos hb' hn
  have clamp : b-L*(r+s)=η := by dsimp [L]; field_simp [hn.ne'] <;> ring
  obtain ⟨R,hR,aR,dR,hit⟩ := upper_endpoint ha' hd' hr hs hn
  let lo : Fin 3→ℝ := ![a+L*r,b-L*(r+s),d+L*s]
  let hi : Fin 3→ℝ := ![a-R*r,b+R*(r+s),d-R*s]
  have hLo (i : Fin 3) : η≤lo i := by
    fin_cases i
    · exact ha.trans (le_add_of_nonneg_right (mul_nonneg hL.le hr))
    · exact clamp.ge
    · exact hd.trans (le_add_of_nonneg_right (mul_nonneg hL.le hs))
  have hHi (i : Fin 3) : η≤hi i := by
    fin_cases i
    · change η≤a-R*r
      linarith only [aR]
    · exact hb.trans (le_add_of_nonneg_right (mul_nonneg hR.le hn.le))
    · change η≤d-R*s
      linarith only [dR]
  have loMass : ∑ i,lo i=1 := by
    simp only [lo,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    linarith only [mass]
  have hiMass : ∑ i,hi i=1 := by
    simp only [hi,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    linarith only [mass]
  have hit' : a-R*r=η ∨ b+R*(r+s)=η ∨ d-R*s=η := by
    rcases hit with h|h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (Or.inr (by linarith only [h]))
  have left := face _ _ _ (hLo 0) (hLo 1) (hLo 2)
    (by simpa only [Fin.sum_univ_three] using loMass) (Or.inr (Or.inl clamp))
  have right := face _ _ _ (hHi 0) (hHi 1) (hHi 2)
    (by simpa only [Fin.sum_univ_three] using hiMass) hit'
  have mean : (∑ i, lo i*(![x,y,z] : Fin 3→ℝ) i)=∑ i,hi i*(![x,y,z] : Fin 3→ℝ) i := by
    simp only [lo,hi,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    linear_combination (L+R)*drift
  let l := R/(L+R)
  let u := L/(L+R)
  have hTot : 0<L+R := add_pos hL hR
  have hMix : l+u=1 := by dsimp [l,u]; field_simp [hTot.ne'] <;> ring
  have eq : (fun i ↦ l*lo i+u*hi i)=(![a,b,d] : Fin 3→ℝ) := by
    funext i
    fin_cases i <;> simp [lo,hi,l,u] <;> field_simp [hTot.ne'] <;> ring
  rw [← eq]
  exact mix (div_nonneg hR.le hTot.le) (div_nonneg hL.le hTot.le) hMix
    hLo hHi loMass hiMass mean left right

theorem tiltMoment_of_eta_weight_faces {η p γ w x y z : ℝ} (hη : (1/10:ℝ)≤η) (hp : 1≤p)
    (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hW : (23/50:ℝ)≤w) (hHalf : w≤1/2)
    (hxy : x≤y) (hyz : y≤z)
    (face : ∀ a b d : ℝ, η≤a → η≤b → η≤d → a+b+d=1 →
      (a=η ∨ b=η ∨ d=η) → TiltMoment p γ w ![a,b,d] ![x,y,z])
    {a b d : ℝ} (ha : η≤a) (hb : η≤b) (hd : η≤d)
    (mass : a+b+d=1) : TiltMoment p γ w ![a,b,d] ![x,y,z] := by
  apply of_eta_weight_faces (fun a ↦ TiltMoment p γ w a ![x,y,z]) hxy hyz ?_ face ha hb hd mass
  intro l r u v hl hr hMix hu hv huMass hvMass mean left right
  exact tiltMoment_mix_min_tenth hp hγ hγ₁ hW hHalf hl hr hMix
    (fun i ↦ hη.trans (hu i)) (fun i ↦ hη.trans (hv i)) huMass hvMass mean left right

theorem tiltMoment_of_weight_faces {p γ w x y z : ℝ} (hp : 1≤p)
    (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hW : (23/50:ℝ)≤w) (hHalf : w≤1/2)
    (hxy : x≤y) (hyz : y≤z)
    (face : ∀ a b d : ℝ, (13/100:ℝ)≤a → (13/100:ℝ)≤b → (13/100:ℝ)≤d → a+b+d=1 →
      (a=13/100 ∨ b=13/100 ∨ d=13/100) → TiltMoment p γ w ![a,b,d] ![x,y,z])
    {a b d : ℝ} (ha : (13/100:ℝ)≤a) (hb : (13/100:ℝ)≤b) (hd : (13/100:ℝ)≤d)
    (mass : a+b+d=1) : TiltMoment p γ w ![a,b,d] ![x,y,z] :=
  tiltMoment_of_eta_weight_faces (η := 13/100) (by norm_num) hp hγ hγ₁ hW hHalf hxy hyz
    face ha hb hd mass


end HlawkaDualHalfTiltedMix

end

section

open Set HlawkaDualHalfFar HlawkaDualHalfTiltedUnit HlawkaDualHalfTiltedTensor
open HlawkaDualHalfTiltedOrder HlawkaDualHalfTiltedMix
open HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaDualHalfTiltedLink

set_option autoImplicit false

private theorem perspective_quarter {p m x : ℝ} (hm : 0<m) :
    perspective p m ((1/4)*x)=(1/4:ℝ)^p*(m^(1-p)*|x|^p) := by
  unfold perspective
  rw [show ((1/4:ℝ)*x)/m=(1/4)*(x/m) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4),
    Real.mul_rpow (by norm_num : (0:ℝ)≤1/4) (abs_nonneg _),abs_div,abs_of_pos hm,
    Real.div_rpow (abs_nonneg _) hm.le,Real.rpow_sub hm,Real.rpow_one]
  ring

private theorem perspective_half {p m x : ℝ} (hm : 0<m) :
    perspective p (2*m) ((1/2)*x)=2*(1/4:ℝ)^p*(m^(1-p)*|x|^p) := by
  have same : ((1/2:ℝ)*x)/(2*m)=((1/4)*x)/m := by field_simp [hm.ne'] <;> ring
  calc
    _ = 2*perspective p m ((1/4)*x) := by unfold perspective; rw [same]; ring
    _ = _ := by rw [perspective_quarter hm,mul_assoc]

theorem tiltMoment_iff_gap {p η γ : ℝ} {face : Fin 3} {u : Fin 4→ℝ}
    (hw : 0<u 0) (hU : 0<1-u 0) (ha : ∀ i,0<masses face η u i)
    (hα : ∀ j,0<lightCoeff γ (u 0) (masses face η u j)) :
    TiltMoment p γ (u 0) (masses face η u) (ray u) ↔ 0≤gap p face η γ u := by
  let a := masses face η u
  let z := ray u
  let m := meanValue face η u
  let C := (1/4:ℝ)^p
  have Cpos : 0<C := Real.rpow_pos_of_pos (by norm_num) p
  have pair (j : Fin 3) : perspective p (pairMass face η γ u j) (pairValue face η u j)=
      (2*C)*((lightCoeff γ (u 0) (a j))^(1-p)*|m-a j*z j|^p) :=
    perspective_half (hα j)
  have row (j : Fin 3) : (2:ℝ)*perspective p (rowMass face η u j.succ) (rowValue face η u j.succ)=
      (2*C)*(((1-u 0)*a j)^(1-p)*|a j*z j|^p) := by
    have mass : rowMass face η u j.succ=(1-u 0)*a j := by fin_cases j <;> rfl
    have val : rowValue face η u j.succ=(1/4)*(a j*z j) := by fin_cases j <;> rfl
    rw [mass,val,perspective_quarter (mul_pos hU (ha j))]
    change 2*(C*_)=(2*C)*_
    ring
  have first : (2:ℝ)*perspective p (rowMass face η u 0) (rowValue face η u 0)=
      (2*C)*((u 0)^(1-p)*|m|^p) := by
    change 2*perspective p (u 0) ((-1/4)*m)=(2*C)*((u 0)^(1-p)*|m|^p)
    rw [show ((-1/4:ℝ)*m)=(1/4)*(-m) by ring,perspective_quarter hw,abs_neg]
    change 2*(C*_)=(2*C)*_
    ring
  unfold gap
  rw [Fin.sum_univ_succ,first]
  simp_rw [row,pair,← Finset.mul_sum,← mul_add]
  change (∑ j, (lightCoeff γ (u 0) (a j))^(1-p)*|m-a j*z j|^p)≤
    (u 0)^(1-p)*|m|^p+(∑ j, ((1-u 0)*a j)^(1-p)*|a j*z j|^p) ↔ _
  rw [sub_nonneg]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h (by positivity : 0≤2*C),
    fun h ↦ le_of_mul_le_mul_left h (by positivity : 0<2*C)⟩

theorem tiltMoment_of_gap {p η γ : ℝ} {face : Fin 3} {u : Fin 4→ℝ}
    (hw : 0<u 0) (hU : 0<1-u 0) (ha : ∀ i,0<masses face η u i)
    (hα : ∀ j,0<lightCoeff γ (u 0) (masses face η u j)) (h : 0≤gap p face η γ u) :
    TiltMoment p γ (u 0) (masses face η u) (ray u) :=
  (tiltMoment_iff_gap hw hU ha hα).2 h


theorem tiltMoment_from_eta_tensor_faces {p η γ w : ℝ}
    (hp : 1≤p) (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hW : (23/50:ℝ)≤w) (hHalf : w≤1/2)
    (hη : (1/10:ℝ)≤η) (hη₁ : η<1/3)
    (gate : ∀ (face : Fin 3) (s x t : ℝ), s∈Icc 0 1 → x∈Icc (-1) 1 → t∈Icc 0 1 →
      0≤gap p face η γ ![w,s,x,t])
    (a z : Fin 3→ℝ) (hLight : ∀ j,η≤a j) (mass : ∑ j,a j=1) :
    TiltMoment p γ w a z := by
  refine tiltMoment_of_ordered (by linarith only [hp]) ?_ a z hLight mass
  intro A x y hA hMass hx hxy hy
  have vec : (![A 0,A 1,A 2] : Fin 3→ℝ)=A := by
    funext j
    fin_cases j <;> rfl
  rw [← vec]
  refine tiltMoment_of_eta_weight_faces hη hp hγ hγ₁ hW hHalf hxy hy ?_
    (hA 0) (hA 1) (hA 2) (by simpa only [Fin.sum_univ_three] using hMass)
  intro a b d ha hb hd total edge
  let t := if x<1 then (y-x)/(1-x) else 0
  have hX : x∈Icc (-1:ℝ) 1 := ⟨hx,hxy.trans hy⟩
  have hT : t∈Icc (0:ℝ) 1 := by
    by_cases hh : x<1
    · simpa only [t,if_pos hh] using
        (show (y-x)/(1-x)∈Icc (0:ℝ) 1 from
          ⟨div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hh.le),
            (div_le_one (sub_pos.mpr hh)).2 (by linarith only [hy])⟩)
    · simp [t,hh,Set.mem_Icc]
  have hY : x+(1-x)*t=y := by
    by_cases hh : x<1
    · simp only [t,if_pos hh]
      field_simp [(sub_pos.mpr hh).ne'] <;> ring
    · have h₁ : x=1 := hX.2.antisymm (le_of_not_gt hh)
      have h₂ : y=1 := hy.antisymm (h₁ ▸ hxy)
      simp [h₁,h₂]
  have hRow (j : Fin 3) : η≤(![a,b,d] : Fin 3→ℝ) j := by
    fin_cases j <;> assumption
  have hRowU (j : Fin 3) : (![a,b,d] : Fin 3→ℝ) j≤4/5 := by
    fin_cases j
    · change a≤4/5
      linarith only [total,hb,hd,hη]
    · change b≤4/5
      linarith only [total,ha,hd,hη]
    · change d≤4/5
      linarith only [total,ha,hb,hη]
  have faceGate (face : Fin 3) (s : ℝ) (hS : s∈Icc 0 1)
      (shape : masses face η ![w,s,x,t]=![a,b,d]) :
      TiltMoment p γ w ![a,b,d] ![x,y,1] := by
    have hVal : ray (![w,s,x,t] : Fin 4→ℝ)=![x,y,1] := by
      funext i
      fin_cases i
      · rfl
      · exact hY
      · rfl
    have hPos (i : Fin 3) : 0<masses face η ![w,s,x,t] i := by
      rw [shape]
      linarith only [hRow i,hη]
    have coeff (i : Fin 3) :
        0<lightCoeff γ w (masses face η ![w,s,x,t] i) := by
      rw [shape]
      exact lightCoeff_pos_of_le_four_fifths hγ hγ₁ hW hHalf
        (by linarith only [hRow i,hη]) (hRowU i)
    have h := tiltMoment_of_gap (u := ![w,s,x,t]) (by change 0<w; linarith only [hW])
      (by change 0<1-w; linarith only [hHalf]) hPos coeff (gate face s x t hS hX hT)
    simpa only [shape,hVal,Matrix.cons_val_zero] using h
  have den : 0<1-3*η := by linarith only [hη₁]
  let Aparam := (a-η)/(1-3*η)
  let Bparam := (b-η)/(1-3*η)
  have sa : Aparam∈Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr ha) den.le,
      (div_le_one den).2 (by linarith only [total,hb,hd])⟩
  have sb : Bparam∈Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr hb) den.le,
      (div_le_one den).2 (by linarith only [total,ha,hd])⟩
  have paramA : η+(1-3*η)*Aparam=a := by
    dsimp only [Aparam]
    rw [mul_comm (1-3*η),div_mul_cancel₀ _ den.ne']
    ring
  have paramB : η+(1-3*η)*Bparam=b := by
    dsimp only [Bparam]
    rw [mul_comm (1-3*η),div_mul_cancel₀ _ den.ne']
    ring
  have otherA : η+(1-3*η)*(1-Aparam)=1-η-a := by
    linarith only [paramA,mul_sub (1-3*η) 1 Aparam]
  have otherB : η+(1-3*η)*(1-Bparam)=1-η-b := by
    linarith only [paramB,mul_sub (1-3*η) 1 Bparam]
  rcases edge with isA | isB | isD
  · apply faceGate 0 Bparam sb
    funext i
    fin_cases i <;> simp [masses,paramB,otherB] <;> linarith only [total,isA]
  · apply faceGate 1 Aparam sa
    funext i
    fin_cases i <;> simp [masses,paramA,otherA] <;> linarith only [total,isB]
  · apply faceGate 2 Aparam sa
    funext i
    fin_cases i <;>
      simp [masses,paramA,otherA,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
      linarith only [total,isD]

theorem tiltMoment_from_tensor_faces {p γ w : ℝ}
    (hp : 1≤p) (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hW : (23/50:ℝ)≤w) (hHalf : w≤1/2)
    (gate : ∀ (face : Fin 3) (s x t : ℝ), s∈Icc 0 1 → x∈Icc (-1) 1 → t∈Icc 0 1 →
      0≤gap p face (13/100) γ ![w,s,x,t])
    (a z : Fin 3→ℝ) (hLight : ∀ j,(13/100:ℝ)≤a j) (mass : ∑ j,a j=1) : TiltMoment p γ w a z :=
  tiltMoment_from_eta_tensor_faces hp hγ hγ₁ hW hHalf (by norm_num) (by norm_num) gate a z hLight mass

theorem scalar_budget_from_eta_tensor_faces {p η γ cap : ℝ}
    (hp : 1<p) (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hCap : 1≤cap)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (mass : ∑ i,w i=1)
    (hW : (23/50:ℝ)≤w 0) (hHalf : w 0≤1/2)
    (hη : (1/10:ℝ)≤η) (hη₁ : η<1/3)
    (hLight : ∀ j : Fin 3,η≤w j.succ/(1-w 0))
    (gate : ∀ (face : Fin 3) (s x t : ℝ), s∈Icc 0 1 → x∈Icc (-1) 1 → t∈Icc 0 1 →
      0≤gap p face η γ ![w 0,s,x,t]) : ScalarBudget (p/(p-1)) w cap := by
  refine scalar_budget_of_tilted_unit_min_tenth hp hγ hγ₁ hCap w hw mass hW hHalf
    (fun j ↦ hη.trans (hLight j)) ?_
  intro z _
  have hTotal : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using mass
  have hU : 0<1-w 0 := by linarith only [hHalf]
  have hMass : (∑ j : Fin 3,w j.succ/(1-w 0))=1 := by
    rw [Fin.sum_univ_three]
    change w 1/(1-w 0)+w 2/(1-w 0)+w 3/(1-w 0)=1
    field_simp [hU.ne']
    linarith only [hTotal]
  exact tiltMoment_from_eta_tensor_faces hp.le hγ hγ₁ hW hHalf hη hη₁ gate _ z hLight hMass

theorem scalar_budget_from_tensor_faces {p γ cap : ℝ}
    (hp : 1<p) (hγ : 0≤γ) (hγ₁ : γ≤1/3) (hCap : 1≤cap)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (mass : ∑ i,w i=1)
    (hW : (23/50:ℝ)≤w 0) (hHalf : w 0≤1/2)
    (hLight : ∀ j : Fin 3,(13/100:ℝ)≤w j.succ/(1-w 0))
    (gate : ∀ (face : Fin 3) (s x t : ℝ), s∈Icc 0 1 → x∈Icc (-1) 1 → t∈Icc 0 1 →
      0≤gap p face (13/100) γ ![w 0,s,x,t]) : ScalarBudget (p/(p-1)) w cap :=
  scalar_budget_from_eta_tensor_faces hp hγ hγ₁ hCap w hw mass hW hHalf (by norm_num) (by norm_num) hLight gate


end HlawkaDualHalfTiltedLink

end

section
namespace HlawkaDualHalfFarRational
def realVector {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (v i : ℝ)
@[simp] theorem realVector_update {n : ℕ} (m : Fin n → ℚ) (axis : Fin n) (v : ℚ) :
    realVector (Function.update m axis v)=Function.update (realVector m) axis (v:ℝ) := by
  funext i
  by_cases h : i=axis
  · subst i; simp [realVector]
  · simp [realVector,Function.update_of_ne h]


end HlawkaDualHalfFarRational

end

section
open Set HlawkaDualHalfTiltedTensor HlawkaDualHalfFarRational
namespace HlawkaDualHalfTiltedRational
def TiltCoveredRange (p₀ p₁ : ℝ) (face : Fin 3) (η γ : ℝ) (lo hi : Fin 4→ℝ) : Prop :=
  ∀ p∈Icc p₀ p₁, ∀ u : Fin 4→ℝ, (∀ i,u i∈Icc (lo i) (hi i)) → 0≤gap p face η γ u
structure EndpointExponent where
  num : ℕ
  den : ℕ
def EndpointExponent.rational (q : EndpointExponent) : ℚ := (q.num:ℚ)/q.den
noncomputable def EndpointExponent.real (q : EndpointExponent) : ℝ := (q.num:ℝ)/q.den
theorem coveredJoinCoordinate {face : Fin 3} {e γ p₀ p₁ : ℝ} {lo hi : Fin 4→ℚ}
    (axis : Fin 4) (mid : ℚ)
    (L : TiltCoveredRange p₀ p₁ face e γ (realVector lo) (realVector (Function.update hi axis mid)))
    (R : TiltCoveredRange p₀ p₁ face e γ (realVector (Function.update lo axis mid)) (realVector hi)) :
    TiltCoveredRange p₀ p₁ face e γ (realVector lo) (realVector hi) := by
  rw [realVector_update] at L R
  intro p hp u hu
  rcases le_total (u axis) (mid:ℝ) with ha|ha
  · apply L p hp u
    intro i
    by_cases hIndex : i=axis
    · subst i
      exact ⟨(hu _).1,by simpa using ha⟩
    · simpa [Function.update_of_ne hIndex] using hu i
  · apply R p hp u
    intro i
    by_cases hIndex : i=axis
    · subst i
      exact ⟨by simpa using ha,(hu _).2⟩
    · simpa [Function.update_of_ne hIndex] using hu i

theorem coveredJoinCoordinateExplicit {face : Fin 3} {e γ p₀ p₁ : ℝ} {lo hi leftHi rightLo : Fin 4→ℚ}
    (axis : Fin 4) (mid : ℚ)
    (leftBound : Function.update hi axis mid=leftHi) (rightBound : Function.update lo axis mid=rightLo)
    (L : TiltCoveredRange p₀ p₁ face e γ (realVector lo) (realVector leftHi))
    (R : TiltCoveredRange p₀ p₁ face e γ (realVector rightLo) (realVector hi)) :
    TiltCoveredRange p₀ p₁ face e γ (realVector lo) (realVector hi) := by
  subst leftHi
  subst rightLo
  exact coveredJoinCoordinate axis mid L R

theorem coveredJoinExponent {face : Fin 3} {e γ p₀ mid p₁ : ℝ} {lo hi : Fin 4→ℝ}
    (L : TiltCoveredRange p₀ mid face e γ lo hi) (R : TiltCoveredRange mid p₁ face e γ lo hi) :
    TiltCoveredRange p₀ p₁ face e γ lo hi := by
  intro p hp u hu
  rcases le_total p mid with ha|ha
  · exact L p ⟨hp.1,ha⟩ u hu
  · exact R p ⟨ha,hp.2⟩ u hu


end HlawkaDualHalfTiltedRational

end

section

open MeasureTheory Set
open scoped Interval

namespace HlawkaDualHalfHinge

set_option autoImplicit false

noncomputable def hinge (x : ℝ) : ℝ := max 0 x

theorem hinge_hlawka (x y z : ℝ) :
    hinge (x+y)+hinge (x+z)+hinge (y+z)≤hinge x+hinge y+hinge z+hinge (x+y+z) := by
  simp only [hinge,max_def]
  split_ifs <;> linarith

noncomputable def kernel (p m x t : ℝ) : ℝ :=
  (hinge (x-m*t)+hinge (-x-m*t))*(p*(p-1)*t^(p-2))

theorem kernel_hlawka {p m n k x y z t : ℝ} (hp : 2<p) (ht : 0≤t) :
    kernel p (m+n) (x+y) t+kernel p (m+k) (x+z) t+kernel p (n+k) (y+z) t≤
      kernel p m x t+kernel p n y t+kernel p k z t+kernel p (m+n+k) (x+y+z) t := by
  have pos := hinge_hlawka (x-m*t) (y-n*t) (z-k*t)
  have neg := hinge_hlawka (-x-m*t) (-y-n*t) (-z-k*t)
  have weight : 0≤p*(p-1)*t^(p-2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg ht _)
  have h := mul_le_mul_of_nonneg_right (add_le_add pos neg) weight
  rw [show x-m*t+(y-n*t)+(z-k*t)=x+y+z-(m+n+k)*t by ring,
    show -x-m*t+(-y-n*t)+(-z-k*t)=-(x+y+z)-(m+n+k)*t by ring,
    show x-m*t+(y-n*t)=x+y-(m+n)*t by ring,
    show x-m*t+(z-k*t)=x+z-(m+k)*t by ring,
    show y-n*t+(z-k*t)=y+z-(n+k)*t by ring,
    show -x-m*t+(-y-n*t)=-(x+y)-(m+n)*t by ring,
    show -x-m*t+(-z-k*t)=-(x+z)-(m+k)*t by ring,
    show -y-n*t+(-z-k*t)=-(y+z)-(n+k)*t by ring] at h
  unfold kernel
  ring_nf at h ⊢
  linarith only [h]

private theorem continuous_kernel {p : ℝ} (hp : 2<p) (m x : ℝ) : Continuous (kernel p m x) := by
  unfold kernel hinge
  have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
  fun_prop

theorem integral_hinge {p v M : ℝ} (hp : 2≤p) (hv : 0≤v) (hM : v≤M) :
    (∫ t in (0:ℝ)..M, hinge (v-t)*(p*(p-1)*t^(p-2)))=v^p := by
  let F (t : ℝ) := p*v*t^(p-1)-(p-1)*t^p
  let D (t : ℝ) := (v-t)*(p*(p-1)*t^(p-2))
  have hDeriv (t : ℝ) (ht : 0≤t) : HasDerivAt F (D t) t := by
    have d1 := Real.hasDerivAt_rpow_const (x := t) (p := p-1) (Or.inr (by linarith))
    have d2 := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inr (by linarith))
    have d := (d1.const_mul (p*v)).sub (d2.const_mul (p-1))
    rw [show p-1-1=p-2 by ring] at d
    have factor : t^(p-1)=t*t^(p-2) := calc
      _ = t^((1:ℝ)+(p-2)) := by congr 1; ring
      _ = t^(1:ℝ)*t^(p-2) := Real.rpow_add_of_nonneg ht zero_le_one (by linarith)
      _ = _ := by rw [Real.rpow_one]
    rw [factor] at d
    convert d using 1 <;> first | rfl | (dsimp only [D]; ring)
  have hCont : Continuous (fun t : ℝ ↦ hinge (v-t)*(p*(p-1)*t^(p-2))) := by
    unfold hinge
    have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
      continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
    fun_prop
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := D) (a := (0:ℝ)) (b := v)
    (fun t ht ↦ hDeriv t (by rw [uIcc_of_le hv] at ht; exact ht.1)) (by
      unfold D
      have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
        continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
      exact (show Continuous (fun t : ℝ ↦ (v-t)*(p*(p-1)*t^(p-2))) by fun_prop).intervalIntegrable ..)
  have low : (∫ t in (0:ℝ)..v, hinge (v-t)*(p*(p-1)*t^(p-2)))=∫ t in (0:ℝ)..v,D t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hv] at ht
    simp [D,hinge,max_eq_right (sub_nonneg.mpr ht.2)]
  have high : (∫ t in v..M, hinge (v-t)*(p*(p-1)*t^(p-2)))=0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hM] at ht
    simp [hinge,max_eq_left (sub_nonpos.mpr ht.1)]
  have F0 : F 0=0 := by
    simp [F,Real.zero_rpow (by linarith : p-1≠0),Real.zero_rpow (by linarith : p≠0)]
  have Fv : F v=v^p := by
    rcases hv.eq_or_lt with h | h
    · simpa only [← h,Real.zero_rpow (by linarith : p≠0)] using F0
    · have factor : v*v^(p-1)=v^p := calc
        _ = v^(1:ℝ)*v^(p-1) := by rw [Real.rpow_one]
        _ = v^((1:ℝ)+(p-1)) := (Real.rpow_add h _ _).symm
        _ = _ := by congr 1; ring
      unfold F
      rw [mul_assoc,factor]
      ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable 0 v)
    (hCont.intervalIntegrable v M),low,high,hInt,F0,Fv]
  ring

private theorem hinge_mul {a b : ℝ} (ha : 0≤a) : hinge (a*b)=a*hinge b := by
  rcases le_or_gt 0 b with hb | hb
  · simp [hinge,max_eq_right hb,max_eq_right (mul_nonneg ha hb)]
  · simp [hinge,max_eq_left hb.le,max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hb.le)]

private theorem kernel_value {p m x t : ℝ} (hm : 0<m) (ht : 0≤t) :
    kernel p m x t=m*(hinge (|x/m|-t)*(p*(p-1)*t^(p-2))) := by
  unfold kernel
  suffices h : hinge (x-m*t)+hinge (-x-m*t)=m*hinge (|x/m|-t) by rw [h]; ring
  rcases le_or_gt 0 x with hx | hx
  · have hInactive : hinge (-x-m*t)=0 := by
      unfold hinge
      have hMul := mul_nonneg hm.le ht
      exact max_eq_left (by linarith)
    rw [hInactive,add_zero,abs_of_nonneg (div_nonneg hx hm.le),← hinge_mul hm.le]
    congr 1
    field_simp [hm.ne']
  · have hInactive : hinge (x-m*t)=0 := by
      unfold hinge
      have hMul := mul_nonneg hm.le ht
      exact max_eq_left (by linarith)
    rw [hInactive,zero_add,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx.le hm.le),← hinge_mul hm.le]
    congr 1
    field_simp [hm.ne']

private theorem integral_kernel {p m x M : ℝ} (hp : 2<p) (hm : 0<m) (hM : |x/m|≤M) :
    (∫ t in (0:ℝ)..M,kernel p m x t)=m*|x/m|^p := by
  have zeroM := (abs_nonneg (x/m)).trans hM
  calc
    _ = ∫ t in (0:ℝ)..M,m*(hinge (|x/m|-t)*(p*(p-1)*t^(p-2))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zeroM] at ht
      exact kernel_value hm ht.1
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_hinge hp.le (abs_nonneg (x/m)) hM]

theorem paired_perspective {p m n k x y z : ℝ} (hp : 2<p) (hm : 0<m) (hn : 0<n) (hk : 0<k) :
    (m+n)*|(x+y)/(m+n)|^p+(m+k)*|(x+z)/(m+k)|^p+(n+k)*|(y+z)/(n+k)|^p≤
      m*|x/m|^p+n*|y/n|^p+k*|z/k|^p+(m+n+k)*|(x+y+z)/(m+n+k)|^p := by
  let M := |x/m|+|y/n|+|z/k|+|(x+y)/(m+n)|+|(x+z)/(m+k)|+|(y+z)/(n+k)|+|(x+y+z)/(m+n+k)|
  have hBounds : |x/m|≤M ∧ |y/n|≤M ∧ |z/k|≤M ∧ |(x+y)/(m+n)|≤M ∧
      |(x+z)/(m+k)|≤M ∧ |(y+z)/(n+k)|≤M ∧ |(x+y+z)/(m+n+k)|≤M := by
    dsimp [M]
    have a := abs_nonneg (x/m)
    have b := abs_nonneg (y/n)
    have c := abs_nonneg (z/k)
    have d := abs_nonneg ((x+y)/(m+n))
    have e := abs_nonneg ((x+z)/(m+k))
    have f := abs_nonneg ((y+z)/(n+k))
    have g := abs_nonneg ((x+y+z)/(m+n+k))
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d,e,f,g]
  obtain ⟨hA,hB,hC,hD,hE,hF,hG⟩ := hBounds
  have hM := (abs_nonneg (x/m)).trans hA
  have a := (continuous_kernel hp m x).intervalIntegrable (μ := volume) 0 M
  have b := (continuous_kernel hp n y).intervalIntegrable (μ := volume) 0 M
  have c := (continuous_kernel hp k z).intervalIntegrable (μ := volume) 0 M
  have d := (continuous_kernel hp (m+n) (x+y)).intervalIntegrable (μ := volume) 0 M
  have e := (continuous_kernel hp (m+k) (x+z)).intervalIntegrable (μ := volume) 0 M
  have f := (continuous_kernel hp (n+k) (y+z)).intervalIntegrable (μ := volume) 0 M
  have g := (continuous_kernel hp (m+n+k) (x+y+z)).intervalIntegrable (μ := volume) 0 M
  have h := intervalIntegral.integral_mono_on hM ((d.add e).add f) (((a.add b).add c).add g)
    (fun t ht ↦ kernel_hlawka hp ht.1)
  rw [intervalIntegral.integral_add (d.add e) f, intervalIntegral.integral_add d e,
    intervalIntegral.integral_add ((a.add b).add c) g, intervalIntegral.integral_add (a.add b) c,
    intervalIntegral.integral_add a b, integral_kernel hp hm hA, integral_kernel hp hn hB,
    integral_kernel hp hk hC, integral_kernel hp (add_pos hm hn) hD,
    integral_kernel hp (add_pos hm hk) hE, integral_kernel hp (add_pos hn hk) hF,
    integral_kernel hp (add_pos (add_pos hm hn) hk) hG] at h
  exact h

private theorem as_power_moment (p m x : ℝ) (hm : 0<m) :
    m*|x/m|^p=m^(1-p)*|x|^p := by
  rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le,
    Real.rpow_sub hm,Real.rpow_one]
  ring

theorem half_face {p w₁ w₂ w₃ f₀ f₁ f₂ f₃ : ℝ} (hp : 2<p)
    (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₁+w₂+w₃=1/2) (hSum : f₀+f₁+f₂+f₃=0) :
    (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p≤
      (1/2:ℝ)^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  have h := paired_perspective hp hw₁ hw₂ hw₃ (x := f₁) (y := f₂) (z := f₃)
  rw [as_power_moment _ _ _ (add_pos hw₁ hw₂),as_power_moment _ _ _ (add_pos hw₁ hw₃),
    as_power_moment _ _ _ (add_pos hw₂ hw₃),as_power_moment _ _ _ hw₁,
    as_power_moment _ _ _ hw₂,as_power_moment _ _ _ hw₃,
    as_power_moment _ _ _ (add_pos (add_pos hw₁ hw₂) hw₃),hMass,
    show f₁+f₂+f₃=-f₀ by linarith only [hSum],
    show f₁+f₂=-(f₀+f₃) by linarith only [hSum],
    show f₁+f₃=-(f₀+f₂) by linarith only [hSum],
    show f₂+f₃=-(f₀+f₁) by linarith only [hSum] ] at h
  simp only [abs_neg] at h
  linarith only [h]

theorem paired_light_budget {p w₀ w₁ w₂ w₃ f₀ f₁ f₂ f₃ : ℝ} (hp : 2<p)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2) (hSum : f₀+f₁+f₂+f₃=0) :
    (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p≤
      w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  have h := paired_perspective hp hw₁ hw₂ hw₃ (x := f₁) (y := f₂) (z := f₃)
  rw [as_power_moment _ _ _ (add_pos hw₁ hw₂),as_power_moment _ _ _ (add_pos hw₁ hw₃),
    as_power_moment _ _ _ (add_pos hw₂ hw₃),as_power_moment _ _ _ hw₁,
    as_power_moment _ _ _ hw₂,as_power_moment _ _ _ hw₃,
    as_power_moment _ _ _ (add_pos (add_pos hw₁ hw₂) hw₃),
    show f₁+f₂+f₃=-f₀ by linarith only [hSum],
    show f₁+f₂=-(f₀+f₃) by linarith only [hSum],
    show f₁+f₃=-(f₀+f₂) by linarith only [hSum],
    show f₂+f₃=-(f₀+f₁) by linarith only [hSum] ] at h
  simp only [abs_neg] at h
  have hWeight := Real.rpow_le_rpow_of_nonpos hw₀
    (show w₀≤w₁+w₂+w₃ by linarith only [hMass,hHalf]) (show 1-p≤0 by linarith)
  have hCompare := mul_le_mul_of_nonneg_right hWeight (Real.rpow_nonneg (abs_nonneg f₀) p)
  linarith only [h,hCompare]

theorem paired_light_mass {w₀ w₁ w₂ w₃ : ℝ} (hMass : w₀+w₁+w₂+w₃=1) :
    (w₂+w₃)+(w₁+w₃)+(w₁+w₂)=2*(1-w₀) := by
  linarith only [hMass]


end HlawkaDualHalfHinge

end

section

open MeasureTheory Set HlawkaDualHalfHinge
open scoped BigOperators Interval

namespace HlawkaDualHalfNearEqual

set_option autoImplicit false

private noncomputable def bandWeight (p t : ℝ) : ℝ := p*(p-1)*t^(p-2)

private theorem bandWeight_continuous {p : ℝ} (hp : 2≤p) : Continuous (bandWeight p) := by
  have pow : Continuous (fun t : ℝ ↦ t^(p-2)) := continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
  exact continuous_const.mul pow

private theorem hinge_contrast_continuous (v k : Fin 7 → ℝ) :
    Continuous (fun t ↦ ∑ i, k i * hinge (v i-t)) := by
  apply continuous_finsetSum
  intro i _
  unfold hinge
  fun_prop

private theorem hinge_contrast_integral {p : ℝ} (hp : 2≤p) (v k : Fin 7 → ℝ)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, (∑ i, k i*hinge (v i-t))*bandWeight p t) = ∑ i, k i*(v i)^p := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · congr 1
    ext i
    rw [intervalIntegral.integral_const_mul]
    unfold bandWeight
    rw [integral_hinge hp (hv i).1 (hv i).2]
  · intro i _
    have hHinge : Continuous (fun t ↦ hinge (v i-t)) := by unfold hinge; fun_prop
    exact (continuous_const.mul (hHinge.mul (bandWeight_continuous hp))).intervalIntegrable ..

private theorem hinge_contrast_band {p l : ℝ} (hp : 2≤p) (hl : 0≤l)
    (v k : Fin 7 → ℝ) (hv : ∀ i, v i ∈ Icc l 1)
    (hzero : ∀ t, t≤l → (∑ i, k i*hinge (v i-t))=0)
    (hpos : ∀ t, 0≤∑ i, k i*hinge (v i-t)) :
    (p*(p-1)/2)*l^(p-2)*(∑ i, k i*(v i)^2) ≤ (∑ i, k i*(v i)^p) ∧
      (∑ i, k i*(v i)^p) ≤ (p*(p-1)/2)*(∑ i, k i*(v i)^2) := by
  let G : ℝ→ℝ := fun t ↦ ∑ i, k i*hinge (v i-t)
  let lo := p*(p-1)/2*l^(p-2)
  let hi := p*(p-1)/2
  have hc := hinge_contrast_continuous v k
  have hv₀ (i : Fin 7) : v i ∈ Icc (0:ℝ) 1 := ⟨hl.trans (hv i).1, (hv i).2⟩
  have realBand (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      lo*(G t*2) ≤ G t*bandWeight p t ∧ G t*bandWeight p t ≤ hi*(G t*2) := by
    by_cases h : t≤l
    · have hg : G t=0 := hzero t h
      simp [hg]
    have hlow := Real.rpow_le_rpow hl (le_of_not_ge h) (show 0≤p-2 by linarith)
    have hhigh := Real.rpow_le_rpow ht.1 ht.2 (show 0≤p-2 by linarith)
    rw [Real.one_rpow] at hhigh
    have scale : 0≤G t*(p*(p-1)) := mul_nonneg (hpos t) (mul_nonneg (by linarith) (by linarith))
    have hlo := mul_le_mul_of_nonneg_left hlow scale
    have hhi := mul_le_mul_of_nonneg_left hhigh scale
    dsimp only [lo, hi, bandWeight]
    constructor <;> nlinarith only [hlo,hhi]
  have int2 : (∫ t in (0:ℝ)..1, G t*2)=∑ i, k i*(v i)^2 := by
    have h := hinge_contrast_integral (by norm_num : (2:ℝ)≤2) v k hv₀
    simpa only [bandWeight, sub_self, Real.rpow_zero,
      show (2:ℝ)*(2-1)*1=2 by norm_num, Real.rpow_two] using h
  have gi : IntervalIntegrable (fun t ↦ G t*bandWeight p t) volume 0 1 :=
    (hc.mul (bandWeight_continuous hp)).intervalIntegrable ..
  have g2 : Continuous (fun t ↦ G t*2) := hc.mul continuous_const
  have gl : IntervalIntegrable (fun t ↦ lo*(G t*2)) volume 0 1 :=
    (continuous_const.mul g2).intervalIntegrable ..
  have gu : IntervalIntegrable (fun t ↦ hi*(G t*2)) volume 0 1 :=
    (continuous_const.mul g2).intervalIntegrable ..
  have lower := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    gl gi (fun t ht ↦ (realBand t ht).1)
  have upper := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) gi gu
    (fun t ht ↦ (realBand t ht).2)
  dsimp only [G] at int2 lower upper
  rw [intervalIntegral.integral_const_mul, int2, hinge_contrast_integral hp v k hv₀] at lower upper
  exact ⟨lower, upper⟩

private theorem hinge_smul {a x : ℝ} (ha : 0≤a) : hinge (a*x)=a*hinge x := by
  unfold hinge
  rcases le_or_gt 0 x with h | h
  · rw [max_eq_right h,max_eq_right (mul_nonneg ha h)]
  · rw [max_eq_left h.le,max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha h.le),mul_zero]

private theorem pair_mean_in {a b x y l : ℝ} (ha : 0<a) (hb : 0<b)
    (hx : x ∈ Icc l 1) (hy : y ∈ Icc l 1) : (a*x+b*y)/(a+b) ∈ Icc l 1 := by
  refine ⟨(le_div_iff₀ (add_pos ha hb)).2 ?_, (div_le_iff₀ (add_pos ha hb)).2 ?_⟩
  · have hl := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha.le) (mul_le_mul_of_nonneg_left hy.1 hb.le)
    linarith only [hl]
  · have hu := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le) (mul_le_mul_of_nonneg_left hy.2 hb.le)
    linarith only [hu]

private theorem pair_sq {a b x y : ℝ} (h : 0<a+b) :
    a*x^2+b*y^2-(a+b)*((a*x+b*y)/(a+b))^2=(a*b/(a+b))*(x-y)^2 := by
  field_simp [h.ne']
  ring

theorem variance_band {p η l a b c x y z : ℝ} (hp : 2≤p) (hl : 0≤l) (hη : 0<η)
    (ha : η≤a) (hb : η≤b) (hc : η≤c) (hMass : a+b+c=1)
    (hx : x ∈ Icc l 1) (hy : y ∈ Icc l 1) (hz : z ∈ Icc l 1) :
    let M := a*x+b*y+c*z
    let A := a*x^p+b*y^p+c*z^p
    let B := M^p
    let P := (a+b)*((a*x+b*y)/(a+b))^p+(a+c)*((a*x+c*z)/(a+c))^p+
      (b+c)*((b*y+c*z)/(b+c))^p
    let V := a*x^2+b*y^2+c*z^2-M^2
    (η/(1-η))*(p*(p-1)/2)*l^(p-2)*V ≤ A+B-P ∧ A-B ≤ (p*(p-1)/2)*V := by
  let M := a*x+b*y+c*z
  let X := (a*x+b*y)/(a+b)
  let Y := (a*x+c*z)/(a+c)
  let Z := (b*y+c*z)/(b+c)
  let V : Fin 7 → ℝ := ![x,y,z,M,X,Y,Z]
  let K₁ : Fin 7 → ℝ := ![a,b,c,-1,0,0,0]
  let K₂ : Fin 7 → ℝ := ![a,b,c,1,-(a+b),-(a+c),-(b+c)]
  have hA : 0<a := hη.trans_le ha
  have hB : 0<b := hη.trans_le hb
  have hC : 0<c := hη.trans_le hc
  have hη₁ : 0<1-η := by linarith only [ha,hB,hC,hMass]
  have mI : M∈Icc l 1 := by
    dsimp only [M]
    have low := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx.1 hA.le)
      (mul_le_mul_of_nonneg_left hy.1 hB.le)) (mul_le_mul_of_nonneg_left hz.1 hC.le)
    have high := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx.2 hA.le)
      (mul_le_mul_of_nonneg_left hy.2 hB.le)) (mul_le_mul_of_nonneg_left hz.2 hC.le)
    exact ⟨by nlinarith only [low,congrArg (fun t : ℝ ↦ l*t) hMass],by linarith only [high,hMass]⟩
  have X_I : X∈Icc l 1 := pair_mean_in hA hB hx hy
  have Y_I : Y∈Icc l 1 := pair_mean_in hA hC hx hz
  have Z_I : Z∈Icc l 1 := pair_mean_in hB hC hy hz
  have hV (i : Fin 7) : V i∈Icc l 1 := by
    fin_cases i
    exacts [hx,hy,hz,mI,X_I,Y_I,Z_I]
  have prodX : (a+b)*X=a*x+b*y := by dsimp only [X]; field_simp [show a+b≠0 by positivity]
  have prodY : (a+c)*Y=a*x+c*z := by dsimp only [Y]; field_simp [show a+c≠0 by positivity]
  have prodZ : (b+c)*Z=b*y+c*z := by dsimp only [Z]; field_simp [show b+c≠0 by positivity]
  have subMean (t : ℝ) : a*(x-t)+b*(y-t)+c*(z-t)=M-t := by
    dsimp only [M]
    nlinarith only [congrArg (fun u : ℝ ↦ t*u) hMass]
  have hinge₂ {a' X' r : ℝ} (ha' : 0≤a') : hinge (a'*(X'-r))=a'*hinge (X'-r) := hinge_smul ha'
  have pos₁ (t : ℝ) : 0≤∑ i, K₁ i*hinge (V i-t) := by
    have hxₕ := le_max_right 0 (x-t)
    have hyₕ := le_max_right 0 (y-t)
    have hzₕ := le_max_right 0 (z-t)
    have n := add_nonneg (add_nonneg (mul_nonneg hA.le (le_max_left 0 (x-t)))
      (mul_nonneg hB.le (le_max_left 0 (y-t)))) (mul_nonneg hC.le (le_max_left 0 (z-t)))
    have l := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hxₕ hA.le)
      (mul_le_mul_of_nonneg_left hyₕ hB.le)) (mul_le_mul_of_nonneg_left hzₕ hC.le)
    rw [subMean t] at l
    have j := max_le n l
    simp [Fin.sum_univ_succ,V,K₁,hinge]
    linarith only [j]
  have pos₂ (t : ℝ) : 0≤∑ i, K₂ i*hinge (V i-t) := by
    have h := hinge_hlawka (a*(x-t)) (b*(y-t)) (c*(z-t))
    rw [subMean t,
      show a*(x-t)+b*(y-t)=(a+b)*(X-t) by nlinarith only [prodX],
      show a*(x-t)+c*(z-t)=(a+c)*(Y-t) by nlinarith only [prodY],
      show b*(y-t)+c*(z-t)=(b+c)*(Z-t) by nlinarith only [prodZ],
      hinge₂ (add_nonneg hA.le hB.le),hinge₂ (add_nonneg hA.le hC.le),hinge₂ (add_nonneg hB.le hC.le),
      hinge₂ hA.le,hinge₂ hB.le,hinge₂ hC.le] at h
    simp [Fin.sum_univ_succ,V,K₂]
    linarith only [h]
  have hBelow {v t : ℝ} (hv : v∈Icc l 1) (ht : t≤l) : hinge (v-t)=v-t :=
    max_eq_right (sub_nonneg.mpr (ht.trans hv.1))
  have zero₁ (t : ℝ) (ht : t≤l) : (∑ i, K₁ i*hinge (V i-t))=0 := by
    simp [Fin.sum_univ_succ,V,K₁,hBelow hx ht,hBelow hy ht,hBelow hz ht,hBelow mI ht]
    linarith only [subMean t]
  have zero₂ (t : ℝ) (ht : t≤l) : (∑ i, K₂ i*hinge (V i-t))=0 := by
    simp [Fin.sum_univ_succ,V,K₂,hBelow hx ht,hBelow hy ht,hBelow hz ht,hBelow mI ht,
      hBelow X_I ht,hBelow Y_I ht,hBelow Z_I ht]
    dsimp only [M]
    nlinarith only [prodX,prodY,prodZ,congrArg (fun u : ℝ ↦ t*u) hMass]
  have vPower := (hinge_contrast_band hp hl V K₁ hV zero₁ pos₁).2
  have jPower := (hinge_contrast_band hp hl V K₂ hV zero₂ pos₂).1
  simp [Fin.sum_univ_succ, V, K₁, K₂] at vPower jPower
  have var : a*x^2+b*y^2+c*z^2-M^2=a*b*(x-y)^2+a*c*(x-z)^2+b*c*(y-z)^2 := by
    have fact := congrArg (fun u : ℝ ↦ u*(a*x^2+b*y^2+c*z^2)) hMass
    dsimp only [M]
    nlinarith only [fact]
  have stronger {a' b' c' : ℝ} (ha' : 0<a') (hb' : 0<b') (hc' : η≤c') (hM' : a'+b'+c'=1) :
      η/(1-η)*(a'*b')≤a'*b'/(a'+b')-a'*b' := by
    have sum := add_pos ha' hb'
    have heq : a'*b'/(a'+b')-a'*b'=a'*b'*(c'/(a'+b')) := calc
      _ = a'*b'*((1-(a'+b'))/(a'+b')) := by field_simp [sum.ne'] <;> ring
      _ = _ := by rw [show 1-(a'+b')=c' by linarith only [hM'] ]
    have hu : a'+b'≤1-η := by linarith only [hc',hM']
    rw [heq,mul_comm (η/(1-η))]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (hη.le.trans hc') hc' sum hu) (mul_nonneg ha'.le hb'.le)
  have sX := mul_le_mul_of_nonneg_right (stronger hA hB hc hMass) (sq_nonneg (x-y))
  have sY := mul_le_mul_of_nonneg_right (stronger hA hC hb (by linarith only [hMass])) (sq_nonneg (x-z))
  have sZ := mul_le_mul_of_nonneg_right (stronger hB hC ha (by linarith only [hMass])) (sq_nonneg (y-z))
  have jLower : η/(1-η)*(a*x^2+b*y^2+c*z^2-M^2)≤
      a*x^2+b*y^2+c*z^2+M^2-((a+b)*X^2+(a+c)*Y^2+(b+c)*Z^2) := by
    have pX := pair_sq (x:=x) (y:=y) (add_pos hA hB)
    have pY := pair_sq (x:=x) (y:=z) (add_pos hA hC)
    have pZ := pair_sq (x:=y) (y:=z) (add_pos hB hC)
    change a*x^2+b*y^2-(a+b)*X^2=(a*b/(a+b))*(x-y)^2 at pX
    change a*x^2+c*z^2-(a+c)*Y^2=(a*c/(a+c))*(x-z)^2 at pY
    change b*y^2+c*z^2-(b+c)*Z^2=(b*c/(b+c))*(y-z)^2 at pZ
    rw [var]
    nlinarith only [pX,pY,pZ,var,sX,sY,sZ]
  have coeff : 0≤p*(p-1)/2*l^(p-2) := mul_nonneg
    (div_nonneg (mul_nonneg (by linarith only [hp]) (by linarith only [hp])) (by norm_num))
    (Real.rpow_nonneg hl _)
  have t₂ := mul_le_mul_of_nonneg_left jLower coeff
  change (η/(1-η))*(p*(p-1)/2)*l^(p-2)*(a*x^2+b*y^2+c*z^2-M^2)≤
      a*x^p+b*y^p+c*z^p+M^p-((a+b)*X^p+(a+c)*Y^p+(b+c)*Z^p) ∧
    a*x^p+b*y^p+c*z^p-M^p≤(p*(p-1)/2)*(a*x^2+b*y^2+c*z^2-M^2)
  exact ⟨by nlinarith only [t₂,jPower],by nlinarith only [vPower]⟩


theorem relative_gap {p η a b c x y z : ℝ} (hp : 2≤p) (hη : 0<η)
    (ha : η≤a) (hb : η≤b) (hc : η≤c) (hMass : a+b+c=1)
    (hx : x ∈ Icc (1/2:ℝ) 1) (hy : y ∈ Icc (1/2:ℝ) 1) (hz : z ∈ Icc (1/2:ℝ) 1) :
    let M := a*x+b*y+c*z
    let A := a*x^p+b*y^p+c*z^p
    let B := M^p
    let P := (a+b)*((a*x+b*y)/(a+b))^p+(a+c)*((a*x+c*z)/(a+c))^p+
      (b+c)*((b*y+c*z)/(b+c))^p
    (η/(1-η))*(1/2:ℝ)^(p-2)*(A-B)≤A+B-P := by
  obtain ⟨lower,upper⟩ := variance_band hp (by norm_num : (0:ℝ)≤1/2) hη ha hb hc hMass hx hy hz
  have hη₁ : 0<1-η := by linarith only [hη,ha,hb,hc,hMass]
  have nonneg : 0≤(η/(1-η))*(1/2:ℝ)^(p-2) :=
    mul_nonneg (div_nonneg hη.le hη₁.le) (Real.rpow_nonneg (by norm_num) _)
  dsimp only at lower upper ⊢
  have bound := mul_le_mul_of_nonneg_left upper nonneg
  nlinarith only [bound,lower]


theorem gap_bound {p η reserve a b c x y z : ℝ} (hp : 2≤p) (hη : 0<η)
    (ha : η≤a) (hb : η≤b) (hc : η≤c) (hMass : a+b+c=1)
    (hx : x ∈ Icc (1/2:ℝ) 1) (hy : y ∈ Icc (1/2:ℝ) 1) (hz : z ∈ Icc (1/2:ℝ) 1)
    (hReserve : reserve≤(η/(1-η))*(1/2:ℝ)^(p-2)) :
    let M := a*x+b*y+c*z
    let A := a*x^p+b*y^p+c*z^p
    let B := M^p
    let P := (a+b)*((a*x+b*y)/(a+b))^p+(a+c)*((a*x+c*z)/(a+c))^p+
      (b+c)*((b*y+c*z)/(b+c))^p
    B≤A ∧ P≤(1-reserve)*A+(1+reserve)*B := by
  intro M A B P
  have hA := hη.le.trans ha
  have hB := hη.le.trans hb
  have hC := hη.le.trans hc
  have hAB : 0<a+b := add_pos (hη.trans_le ha) (hη.trans_le hb)
  have eq₁ : a+b+c=1 := hMass
  have eq₂ : a/(a+b)+b/(a+b)=1 := by field_simp [hAB.ne']
  have hx₀ : x∈Ici (0:ℝ) := by exact (by norm_num : (0:ℝ)≤1/2).trans hx.1
  have hy₀ : y∈Ici (0:ℝ) := by exact (by norm_num : (0:ℝ)≤1/2).trans hy.1
  have hz₀ : z∈Ici (0:ℝ) := by exact (by norm_num : (0:ℝ)≤1/2).trans hz.1
  have hab₀ : (a*x+b*y)/(a+b)∈Ici (0:ℝ) := div_nonneg
    (add_nonneg (mul_nonneg hA hx₀) (mul_nonneg hB hy₀)) hAB.le
  have power := convexOn_rpow (show 1≤p by linarith only [hp])
  have ab := power.2 hx₀ hy₀ (div_nonneg hA hAB.le) (div_nonneg hB hAB.le) eq₂
  have abc := power.2 hab₀ hz₀ hAB.le hC eq₁
  simp only [smul_eq_mul] at ab abc
  rw [show a/(a+b)*x+b/(a+b)*y=(a*x+b*y)/(a+b) by ring] at ab
  have multiply := mul_le_mul_of_nonneg_left ab hAB.le
  have abx : (a+b)*((a*x+b*y)/(a+b))=a*x+b*y := by field_simp [hAB.ne']
  have abp : (a+b)*(a/(a+b)*x^p+b/(a+b)*y^p)=a*x^p+b*y^p := by
    field_simp [hAB.ne'] <;> ring
  rw [abp] at multiply
  rw [abx] at abc
  have avg : B≤A := by dsimp only [A,B,M]; linarith only [multiply,abc]
  have g := relative_gap hp hη ha hb hc hMass hx hy hz
  change (η/(1-η))*(1/2:ℝ)^(p-2)*(A-B)≤A+B-P at g
  have step := mul_le_mul_of_nonneg_right hReserve (sub_nonneg.mpr avg)
  exact ⟨avg,by nlinarith only [g,step]⟩


end HlawkaDualHalfNearEqual

end

section

open Set HlawkaDualInterpolation
open scoped BigOperators

namespace HlawkaDualAffinePowerTaylor

set_option autoImplicit false

private theorem affine {m v t : ℝ} : HasDerivAt (fun s : ℝ ↦ m+v*s) v t := by
  simpa using ((hasDerivAt_id t).const_mul v).const_add m

theorem first {r m v t : ℝ} (ht : 0<m+v*t) :
    HasDerivAt (fun s : ℝ ↦ (m+v*s)^(-r)) (-r*v*(m+v*t)^(-r-1)) t := by
  have bound := Real.hasDerivAt_rpow_const (x := m+v*t) (p := -r) (Or.inl ht.ne')
  convert bound.comp t (affine (m := m) (v := v) (t := t)) using 1 <;> first | rfl | ring

theorem second {r m v t : ℝ} (ht : 0<m+v*t) :
    HasDerivAt (fun s : ℝ ↦ -r*v*(m+v*s)^(-r-1))
      (r*(r+1)*v^2*(m+v*t)^(-r-2)) t := by
  have bound := Real.hasDerivAt_rpow_const (x := m+v*t) (p := -r-1) (Or.inl ht.ne')
  have h := (bound.comp t (affine (m := m) (v := v) (t := t))).const_mul (-r*v)
  rw [show -r-1-1 = -r-2 by ring] at h
  convert h using 1 <;> first | rfl | ring

theorem weighted_lower_taylor {ι : Type*} [Fintype ι] (r s L : ℝ) (hs : 0≤s)
    (x v c : ι → ℝ) (pos : ∀ i t, t∈Icc 0 s → 0<x i+v i*t)
    (curvature : ∀ t∈Icc 0 s,
      L≤∑ i,c i*(r*(r+1)*(v i)^2*(x i+v i*t)^(-r-2))) :
    (∑ i,c i*(x i)^(-r))+s*(∑ i,c i*(-r*v i*(x i)^(-r-1)))+(L/2)*s^2 ≤
      ∑ i,c i*(x i+v i*s)^(-r) := by
  let F t := ∑ i,c i*(x i+v i*t)^(-r)
  let D t := ∑ i,c i*(-r*v i*(x i+v i*t)^(-r-1))
  let DD t := ∑ i,c i*(r*(r+1)*(v i)^2*(x i+v i*t)^(-r-2))
  have d₁ (t : ℝ) (ht : t∈Icc 0 s) : HasDerivAt F (D t) t :=
    HasDerivAt.fun_sum (fun i _ ↦ (first (r := r) (pos i t ht)).const_mul (c i))
  have d₂ (t : ℝ) (ht : t∈Icc 0 s) : HasDerivAt D (DD t) t :=
    HasDerivAt.fun_sum (fun i _ ↦ (second (r := r) (pos i t ht)).const_mul (c i))
  have h := upper_taylor_of_second_derivative (F := fun t ↦ -F t) (D := fun t ↦ -D t)
    (DD := fun t ↦ -DD t) (M := -L) hs
    (fun t ht ↦ (d₁ t ht).neg.continuousAt.continuousWithinAt) (d₁ 0 ⟨le_rfl,hs⟩).neg
    (fun t ht ↦ (d₁ t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ (d₂ t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ neg_le_neg (curvature t (interior_subset ht)))
  simp only [F,D,mul_zero,add_zero] at h
  linarith only [h]


end HlawkaDualAffinePowerTaylor

end

section

open Set HlawkaDualInterpolation
open scoped BigOperators

namespace HlawkaDualHalfTiltedTaylor

set_option autoImplicit false

noncomputable def gap (r A B : ℝ) (loss mass drift : Fin 3→ℝ) (t : ℝ) : ℝ :=
  A*(1/2+t)^(-r)+B*(1/2-t)^(-r)-∑ i,loss i*(mass i+drift i*t)^(-r)

noncomputable def slopeAtZero (r A B : ℝ) (loss mass drift : Fin 3→ℝ) : ℝ :=
  r*(B-A)*(1/2)^(-r-1)+∑ i,loss i*(r*drift i)*(mass i)^(-r-1)

noncomputable def curvatureFactor (r A B : ℝ) (loss mass drift : Fin 3→ℝ) (t : ℝ) : ℝ :=
  A*(1/2+t)^(-r-2)+B*(1/2-t)^(-r-2)-∑ i,loss i*(drift i)^2*(mass i+drift i*t)^(-r-2)

theorem lower_taylor {r A B δ M : ℝ} (hr : 0≤r) (hd : 0≤δ) (hdHalf : δ<1/2)
    (loss mass drift : Fin 3→ℝ) (positive : ∀ i t, t∈Icc 0 δ → 0<mass i+drift i*t)
    (bound : ∀ t∈Icc 0 δ, M≤curvatureFactor r A B loss mass drift t) :
    gap r A B loss mass drift 0+δ*slopeAtZero r A B loss mass drift+r*(r+1)*M/2*δ^2≤
      gap r A B loss mass drift δ := by
  let F := gap r A B loss mass drift
  let D t := A*(-r*1*(1/2+1*t)^(-r-1))+B*(-r*(-1)*(1/2+(-1)*t)^(-r-1))-
    ∑ i,loss i*(-r*drift i*(mass i+drift i*t)^(-r-1))
  let DD t := A*(r*(r+1)*1^2*(1/2+1*t)^(-r-2))+B*(r*(r+1)*(-1)^2*(1/2+(-1)*t)^(-r-2))-
    ∑ i,loss i*(r*(r+1)*(drift i)^2*(mass i+drift i*t)^(-r-2))
  have plus {t : ℝ} (ht : t∈Icc 0 δ) : 0<(1/2:ℝ)+1*t := by linarith only [ht.1]
  have minus {t : ℝ} (ht : t∈Icc 0 δ) : 0<(1/2:ℝ)+(-1)*t := by linarith only [ht.2,hdHalf]
  have d₁ (t : ℝ) (ht : t∈Icc 0 δ) : HasDerivAt F (D t) t := by
    have a := (HlawkaDualAffinePowerTaylor.first (r := r) (plus ht)).const_mul A
    have b := (HlawkaDualAffinePowerTaylor.first (r := r) (minus ht)).const_mul B
    have pairs : HasDerivAt (fun t ↦ ∑ i,loss i*(mass i+drift i*t)^(-r))
        (∑ i,loss i*(-r*drift i*(mass i+drift i*t)^(-r-1))) t :=
      HasDerivAt.fun_sum (fun i _ ↦ (HlawkaDualAffinePowerTaylor.first (r := r) (positive i t ht)).const_mul (loss i))
    have aligned : (fun y : ℝ ↦ A*(1/2+1*y)^(-r)+B*(1/2+(-1)*y)^(-r)-
        ∑ i,loss i*(mass i+drift i*y)^(-r))=F := by
      funext y
      simp [F,gap,sub_eq_add_neg]
    rw [← aligned]
    exact (a.add b).sub pairs
  have d₂ (t : ℝ) (ht : t∈Icc 0 δ) : HasDerivAt D (DD t) t := by
    have a := (HlawkaDualAffinePowerTaylor.second (r := r) (plus ht)).const_mul A
    have b := (HlawkaDualAffinePowerTaylor.second (r := r) (minus ht)).const_mul B
    have pairs : HasDerivAt (fun t ↦ ∑ i,loss i*(-r*drift i*(mass i+drift i*t)^(-r-1)))
        (∑ i,loss i*(r*(r+1)*(drift i)^2*(mass i+drift i*t)^(-r-2))) t :=
      HasDerivAt.fun_sum (fun i _ ↦ (HlawkaDualAffinePowerTaylor.second (r := r) (positive i t ht)).const_mul (loss i))
    exact (a.add b).sub pairs
  have factor (t : ℝ) : DD t=r*(r+1)*curvatureFactor r A B loss mass drift t := by
    simp only [DD,curvatureFactor,one_pow,one_mul,mul_one,neg_sq,neg_one_mul,← sub_eq_add_neg]
    have hPair (i : Fin 3) := show
        loss i*(r*(r+1)*(drift i)^2*(mass i+drift i*t)^(-r-2))=
          (r*(r+1))*(loss i*(drift i)^2*(mass i+drift i*t)^(-r-2)) by ring
    simp_rw [hPair,← Finset.mul_sum]
    ring
  have bound' (t : ℝ) (ht : t∈Icc 0 δ) : r*(r+1)*M≤DD t := by
    rw [factor]
    exact mul_le_mul_of_nonneg_left (bound t ht) (mul_nonneg hr (by linarith only [hr]))
  have h := upper_taylor_of_second_derivative (F := fun t ↦ -F t) (D := fun t ↦ -D t)
    (DD := fun t ↦ -DD t) (M := -(r*(r+1)*M)) hd
    (fun t ht ↦ (d₁ t ht).neg.continuousAt.continuousWithinAt) (d₁ 0 ⟨le_rfl,hd⟩).neg
    (fun t ht ↦ (d₁ t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ (d₂ t (interior_subset ht)).neg.hasDerivWithinAt) (fun t ht ↦ neg_le_neg (bound' t (interior_subset ht)))
  have slopeEq : D 0=slopeAtZero r A B loss mass drift := by
    simp only [D,slopeAtZero,mul_zero,add_zero]
    have hPair (i : Fin 3) := show loss i*(-r*drift i*(mass i)^(-r-1))=
        -(loss i*(r*drift i)*(mass i)^(-r-1)) by ring
    simp_rw [hPair,Finset.sum_neg_distrib]
    ring
  rw [slopeEq] at h
  dsimp only [F] at h
  nlinarith only [h]


end HlawkaDualHalfTiltedTaylor

end

section

open Set HlawkaDualHalfTiltedTaylor
open scoped BigOperators

namespace HlawkaDualHalfTiltedMomentTaylor

set_option autoImplicit false

private theorem half_power (r : ℝ) : (1/2:ℝ)^(-r)=(2:ℝ)^r := by
  rw [one_div,Real.inv_rpow (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),inv_inv]

private theorem mass_power {s r : ℝ} (hs : 0<s) : s^(r+1)*(s/2)^(-r)=(2:ℝ)^r*s := by
  rw [show s/2=s*(1/2) by ring,Real.mul_rpow hs.le (by norm_num),half_power]
  calc
    _ = (2:ℝ)^r*(s^(r+1)*s^(-r)) := by ring
    _ = _ := by rw [← Real.rpow_add hs,show r+1+(-r)=1 by ring,Real.rpow_one]

private theorem mass_power_next {s r : ℝ} (hs : 0<s) : s^(r+1)*(s/2)^(-r-1)=(2:ℝ)^r*2 := by
  rw [show -r-1=-(r+1) by ring,show s/2=s*(1/2) by ring,Real.mul_rpow hs.le (by norm_num),half_power]
  calc
    _ = (2:ℝ)^(r+1)*(s^(r+1)*s^(-(r+1))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hs,add_neg_cancel,Real.rpow_zero,mul_one,
        Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]

theorem tilted_moment_lower_taylor {r δ γ A B M : ℝ} (hr : 0≤r) (hd : 0≤δ) (hdHalf : δ<1/2)
    (a v : Fin 3→ℝ) (ha : ∀ i,a i<1)
    (positive : ∀ i t, t∈Icc 0 δ → 0<(1-a i)/2+2*γ*(a i-1/3)*t)
    (bound : ∀ t∈Icc 0 δ, M≤curvatureFactor r A B (fun i ↦ (1-a i)^(r+1)*(v i)^(r+1))
      (fun i ↦ (1-a i)/2) (fun i ↦ 2*γ*(a i-1/3)) t) :
    let P := ∑ i,(1-a i)*(v i)^(r+1)
    let T := ∑ i,(a i-1/3)*(v i)^(r+1)
    (2:ℝ)^r*(A+B-P+δ*(-2*r*(A-B)+4*r*γ*T))+r*(r+1)*M/2*δ^2 ≤
      gap r A B (fun i ↦ (1-a i)^(r+1)*(v i)^(r+1)) (fun i ↦ (1-a i)/2) (fun i ↦ 2*γ*(a i-1/3)) δ := by
  let loss i := (1-a i)^(r+1)*(v i)^(r+1)
  let mass i := (1-a i)/2
  let drift i := 2*γ*(a i-1/3)
  let P := ∑ i,(1-a i)*(v i)^(r+1)
  let T := ∑ i,(a i-1/3)*(v i)^(r+1)
  have hPos (i : Fin 3) : 0<1-a i := sub_pos.mpr (ha i)
  have first (i : Fin 3) : loss i*(mass i)^(-r)=(2:ℝ)^r*((1-a i)*(v i)^(r+1)) := by
    dsimp only [loss,mass]
    calc
      _ = ((1-a i)^(r+1)*((1-a i)/2)^(-r))*(v i)^(r+1) := by ring
      _ = _ := by rw [mass_power (hPos i)]; ring
  have next (i : Fin 3) : loss i*(r*drift i)*(mass i)^(-r-1)=
      (2:ℝ)^r*(4*r*γ)*((a i-1/3)*(v i)^(r+1)) := by
    dsimp only [loss,mass,drift]
    calc
      _ = ((1-a i)^(r+1)*((1-a i)/2)^(-r-1))*r*(2*γ*(a i-1/3))*(v i)^(r+1) := by ring
      _ = _ := by rw [mass_power_next (hPos i)]; ring
  have value : gap r A B loss mass drift 0=(2:ℝ)^r*(A+B-P) := by
    simp only [gap,add_zero,sub_zero,mul_zero,half_power]
    simp_rw [first,← Finset.mul_sum]
    dsimp only [P]
    ring
  have hp : (1/2:ℝ)^(-r-1)=(2:ℝ)^r*2 := by
    rw [show -r-1=-(r+1) by ring,half_power,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  have slope : slopeAtZero r A B loss mass drift=(2:ℝ)^r*(-2*r*(A-B)+4*r*γ*T) := by
    rw [slopeAtZero,hp]
    simp_rw [next,← Finset.mul_sum]
    dsimp only [T]
    ring
  have h := lower_taylor hr hd hdHalf loss mass drift positive bound
  rw [value,slope] at h
  change (2:ℝ)^r*(A+B-P+δ*(-2*r*(A-B)+4*r*γ*T))+r*(r+1)*M/2*δ^2≤gap r A B loss mass drift δ
  nlinarith only [h]


end HlawkaDualHalfTiltedMomentTaylor

end

section

open Finset HlawkaDualHalfTiltedUnit
open scoped BigOperators

namespace HlawkaDualHalfTiltedPositiveRays

set_option autoImplicit false

noncomputable def average (a z : Fin 3→ℝ) : ℝ := ∑ i,a i*z i

noncomputable def pairAverage (a z : Fin 3→ℝ) (i : Fin 3) : ℝ :=
  (average a z-a i*z i)/(1-a i)

theorem average_bounds (a z : Fin 3→ℝ) {lo hi : ℝ} (ha : ∀ i,0≤a i) (mass : ∑ i,a i=1)
    (bounds : ∀ i,lo≤z i ∧ z i≤hi) : lo≤average a z ∧ average a z≤hi := by
  unfold average
  have left := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (bounds i).1 (ha i))
  have right := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (bounds i).2 (ha i))
  rw [← sum_mul,mass,one_mul] at left right
  exact ⟨left,right⟩

theorem pairAverage_bounds (a z : Fin 3→ℝ) {lo hi : ℝ} (ha : ∀ i,0≤a i ∧ a i<1)
    (mass : ∑ i,a i=1) (bounds : ∀ i,lo≤z i ∧ z i≤hi) (i : Fin 3) :
    lo≤pairAverage a z i ∧ pairAverage a z i≤hi := by
  have memI : i∈(univ : Finset (Fin 3)) := mem_univ i
  have weights : (∑ j ∈ univ.erase i,a j)=1-a i := by
    have e := sum_erase_add univ a memI
    rw [mass] at e
    linarith only [e]
  have numerator : (∑ j ∈ univ.erase i,a j*z j)=average a z-a i*z i := by
    have e := sum_erase_add univ (fun j ↦ a j*z j) memI
    change (∑ j ∈ univ.erase i,a j*z j)+a i*z i=average a z at e
    linarith only [e]
  have left := sum_le_sum (s := univ.erase i) (fun j _ ↦ mul_le_mul_of_nonneg_left (bounds j).1 (ha j).1)
  have right := sum_le_sum (s := univ.erase i) (fun j _ ↦ mul_le_mul_of_nonneg_left (bounds j).2 (ha j).1)
  rw [← sum_mul,weights,numerator] at left right
  have den := sub_pos.mpr (ha i).2
  exact ⟨(le_div_iff₀ den).2 (by linarith only [left]),(div_le_iff₀ den).2 (by linarith only [right])⟩

theorem pairAverage_sub (a z : Fin 3→ℝ) (i : Fin 3) (hi : a i<1) :
    pairAverage a z i=average a z-(a i/(1-a i))*(z i-average a z) := by
  unfold pairAverage
  field_simp [(sub_pos.mpr hi).ne']
  ring

theorem weighted_deviations_centered (a z : Fin 3→ℝ) (mass : ∑ i,a i=1) :
    ∑ i,a i*(z i-average a z)=0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,mass,one_mul]
  exact sub_self (average a z)

theorem moment_of_positive_gap {r δ γ : ℝ} (hd : 0≤δ) (a z : Fin 3→ℝ)
    (ha : ∀ i,0<a i ∧ a i<1) (hz : ∀ i,0≤z i) (hPair : ∀ i,0≤pairAverage a z i)
    (hGap : 0≤HlawkaDualHalfTiltedTaylor.gap r (∑ i,a i*(z i)^(r+1)) ((average a z)^(r+1))
      (fun i ↦ (1-a i)^(r+1)*(pairAverage a z i)^(r+1))
      (fun i ↦ (1-a i)/2) (fun i ↦ 2*γ*(a i-1/3)) δ) :
    TiltMoment (r+1) γ (1/2-δ) a z := by
  let M := average a z
  have m₀ : 0≤M := sum_nonneg (fun i _ ↦ mul_nonneg (ha i).1.le (hz i))
  have u₀ : 0≤(1/2:ℝ)+δ := add_nonneg (by norm_num) hd
  have row (i : Fin 3) : (((1/2:ℝ)+δ)*a i)^(-r)*|a i*z i|^(r+1)=
      ((1/2:ℝ)+δ)^(-r)*(a i*(z i)^(r+1)) := by
    rw [Real.mul_rpow u₀ (ha i).1.le,abs_of_nonneg (mul_nonneg (ha i).1.le (hz i)),
      Real.mul_rpow (ha i).1.le (hz i)]
    calc
      _ = ((1/2:ℝ)+δ)^(-r)*(a i^(-r)*a i^(r+1))*(z i)^(r+1) := by ring
      _ = _ := by rw [← Real.rpow_add (ha i).1,show -r+(r+1)=1 by ring,Real.rpow_one,mul_assoc]
  have num (i : Fin 3) : M-a i*z i=(1-a i)*pairAverage a z i := by
    unfold pairAverage; dsimp only [M]
    rw [mul_comm (1-a i),div_mul_cancel₀ _ (sub_pos.mpr (ha i).2).ne']
  have pair (i : Fin 3) : |M-a i*z i|^(r+1)=(1-a i)^(r+1)*(pairAverage a z i)^(r+1) := by
    rw [num,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (ha i).2.le) (hPair i)),
      Real.mul_rpow (sub_nonneg.mpr (ha i).2.le) (hPair i)]
  have tilt (i : Fin 3) : lightCoeff γ (1/2-δ) (a i)=(1-a i)/2+(2*γ*(a i-1/3))*δ := by
    unfold lightCoeff
    ring
  unfold TiltMoment
  change (∑ i,(lightCoeff γ (1/2-δ) (a i))^(1-(r+1))*|M-a i*z i|^(r+1))≤
    (1/2-δ)^(1-(r+1))*|M|^(r+1)+(∑ i,((1-(1/2-δ))*a i)^(1-(r+1))*|a i*z i|^(r+1))
  rw [show 1-(r+1)=-r by ring,show (1-(1/2-δ):ℝ)=1/2+δ by ring,abs_of_nonneg m₀]
  simp_rw [row,pair,tilt,← Finset.mul_sum]
  unfold HlawkaDualHalfTiltedTaylor.gap at hGap
  have h := sub_nonneg.mp hGap
  simpa only [mul_comm,mul_left_comm,mul_assoc,add_comm] using h


end HlawkaDualHalfTiltedPositiveRays

end

section

open Set Finset HlawkaDualInterpolation
open scoped BigOperators

namespace HlawkaDualHalfTiltedWeightBounds

set_option autoImplicit false

noncomputable def coefficientSquare (x : ℝ) : ℝ := (x-1/3)^2/(1-x)

private theorem coefficient_shape {x : ℝ} (hx : x<1) :
    coefficientSquare x=(4/9)*(1-x)⁻¹-1/3-x := by
  unfold coefficientSquare
  field_simp [(sub_pos.mpr hx).ne']
  ring

theorem weight_upper_of_min {η : ℝ} (a : Fin 3→ℝ) (ha : ∀ i,η≤a i) (mass : ∑ i,a i=1) (i : Fin 3) :
    a i≤1-2*η := by
  have total : a 0+a 1+a 2=1 := by simpa only [Fin.sum_univ_three] using mass
  fin_cases i
  · change a 0≤1-2*η
    linarith only [total,ha 1,ha 2]
  · change a 1≤1-2*η
    linarith only [total,ha 0,ha 2]
  · change a 2≤1-2*η
    linarith only [total,ha 0,ha 1]

theorem coefficient_square_sum {η : ℝ} (hη : 0<η) (hη₁ : η<1/3)
    (a : Fin 3→ℝ) (ha : ∀ i,η≤a i) (mass : ∑ i,a i=1) :
    (∑ i,coefficientSquare (a i))≤2*coefficientSquare η+coefficientSquare (1-2*η) := by
  let top := 1-2*η
  have hTop : top<1 := by dsimp only [top]; linarith only [hη]
  have hFloor : η<1 := by linarith only [hη₁]
  have hden : 0<top-η := by dsimp only [top]; linarith only [hη₁]
  have ht (i : Fin 3) : a i≤top := weight_upper_of_min a ha mass i
  let weight i := (a i-η)/(top-η)
  have lam₀ (i : Fin 3) : 0≤weight i := div_nonneg (sub_nonneg.mpr (ha i)) hden.le
  have lam₁ (i : Fin 3) : weight i≤1 := (div_le_one hden).2 (sub_le_sub_right (ht i) η)
  have lamMass : ∑ i,weight i=1 := by
    change (∑ i,(a i-η)/(top-η))=1
    rw [← sum_div,sum_sub_distrib,mass,sum_const,card_univ,Fintype.card_fin]
    have e : 1-(3:ℕ) • η=top-η := by dsimp only [top]; norm_num; ring
    rw [e,div_self hden.ne']
  have each (i : Fin 3) : coefficientSquare (a i)≤
      (1-weight i)*coefficientSquare η+weight i*coefficientSquare top := by
    have t : weight i*(top-η)=a i-η := div_mul_cancel₀ _ hden.ne'
    have center : (1-weight i)*(1-η)+weight i*(1-top)=1-a i := by linear_combination -t
    have hInv := (convex_negative_power (r := -1) (by norm_num)).2
      (show 1-η∈Ioi (0:ℝ) from sub_pos.mpr hFloor) (show 1-top∈Ioi (0:ℝ) from sub_pos.mpr hTop)
      (sub_nonneg.mpr (lam₁ i)) (lam₀ i) (by ring : 1-weight i+weight i=1)
    simp only [smul_eq_mul,Real.rpow_neg_one,center] at hInv
    rw [coefficient_shape ((ht i).trans_lt hTop),coefficient_shape hFloor,coefficient_shape hTop]
    have h := mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ)≤4/9)
    nlinarith only [h,t]
  calc
    _ ≤ ∑ i, ((1-weight i)*coefficientSquare η+weight i*coefficientSquare top) := sum_le_sum (fun i _ ↦ each i)
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,lamMass]
      norm_num [top]

theorem weighted_variance_eq {ι : Type*} [Fintype ι] (a z : ι→ℝ) (mass : ∑ i,a i=1) :
    let m := ∑ i,a i*z i
    (∑ i,a i*(z i-m)^2)=(∑ i,a i*(z i)^2)-m^2 := by
  let m := ∑ i,a i*z i
  change (∑ i,a i*(z i-m)^2)=(∑ i,a i*(z i)^2)-m^2
  calc
    _ = ∑ i, ((a i*(z i)^2-(2*m)*(a i*z i))+m^2*a i) := sum_congr rfl (fun i _ ↦ by ring)
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,mass,mul_one]
      change (∑ i,a i*(z i)^2)-2*m*m+m^2=(∑ i,a i*(z i)^2)-m^2
      ring

theorem bounded_weighted_variance {ι : Type*} [Fintype ι] (a z : ι→ℝ) {lo hi : ℝ}
    (ha : ∀ i,0≤a i) (mass : ∑ i,a i=1) (bounds : ∀ i,lo≤z i ∧ z i≤hi) :
    let m := ∑ i,a i*z i
    (∑ i,a i*(z i-m)^2)≤(hi-lo)^2/4 := by
  let m := ∑ i,a i*z i
  have spread (i : ι) : a i*(z i)^2≤(lo+hi)*(a i*z i)-(lo*hi)*a i := by
    have h := mul_nonneg (ha i) (mul_nonneg (sub_nonneg.mpr (bounds i).1) (sub_nonneg.mpr (bounds i).2))
    nlinarith only [h]
  have second : (∑ i,a i*(z i)^2)≤(lo+hi)*m-lo*hi := by
    calc
      _ ≤ ∑ i, ((lo+hi)*(a i*z i)-(lo*hi)*a i) := sum_le_sum (fun i _ ↦ spread i)
      _ = _ := by rw [sum_sub_distrib,← mul_sum,← mul_sum,mass,mul_one]
  change (∑ i,a i*(z i-m)^2)≤(hi-lo)^2/4
  rw [weighted_variance_eq a z mass]
  nlinarith only [second,sq_nonneg (m-(lo+hi)/2)]


end HlawkaDualHalfTiltedWeightBounds

end

section

open Set HlawkaDualHalfTiltedPositiveRays HlawkaDualHalfTiltedWeightBounds
open scoped BigOperators

namespace HlawkaDualHalfTiltedNormalizedMoments

set_option autoImplicit false

theorem contrast_bounds {p l η : ℝ} (hp : 2≤p) (hl : 0≤l) (hη : 0<η)
    (a z : Fin 3→ℝ) (ha : ∀ i,η≤a i) (mass : ∑ i,a i=1) (bounds : ∀ i,z i∈Icc l 1) :
    let m := average a z
    let A := ∑ i,a i*(z i)^p
    let B := m^p
    let P := ∑ i,(1-a i)*(pairAverage a z i)^p
    let V := ∑ i,a i*(z i-m)^2
    (η/(1-η))*(p*(p-1)/2)*l^(p-2)*V≤A+B-P ∧ A-B≤(p*(p-1)/2)*V := by
  have total : a 0+a 1+a 2=1 := by simpa only [Fin.sum_univ_three] using mass
  have p12 : pairAverage a z 0=(a 1*z 1+a 2*z 2)/(a 1+a 2) := by
    unfold pairAverage average
    rw [Fin.sum_univ_three,show 1-a 0=a 1+a 2 by linarith only [total]]
    congr 1
    ring
  have p02 : pairAverage a z 1=(a 0*z 0+a 2*z 2)/(a 0+a 2) := by
    unfold pairAverage average
    rw [Fin.sum_univ_three,show 1-a 1=a 0+a 2 by linarith only [total]]
    congr 1
    ring
  have p01 : pairAverage a z 2=(a 0*z 0+a 1*z 1)/(a 0+a 1) := by
    unfold pairAverage average
    rw [Fin.sum_univ_three,show 1-a 2=a 0+a 1 by linarith only [total]]
    congr 1
    ring
  have pairs : (∑ i,(1-a i)*(pairAverage a z i)^p)=
      (a 0+a 1)*((a 0*z 0+a 1*z 1)/(a 0+a 1))^p+
      (a 0+a 2)*((a 0*z 0+a 2*z 2)/(a 0+a 2))^p+
      (a 1+a 2)*((a 1*z 1+a 2*z 2)/(a 1+a 2))^p := by
    rw [Fin.sum_univ_three,p12,p02,p01,
      show 1-a 0=a 1+a 2 by linarith only [total],
      show 1-a 1=a 0+a 2 by linarith only [total],
      show 1-a 2=a 0+a 1 by linarith only [total]]
    ring
  have wanted := HlawkaDualHalfNearEqual.variance_band hp hl hη (ha 0) (ha 1) (ha 2) total
    (bounds 0) (bounds 1) (bounds 2)
  dsimp only at wanted ⊢
  rw [pairs]
  unfold average
  rw [weighted_variance_eq a z mass]
  simpa only [Fin.sum_univ_three] using wanted

theorem variance_rescale {r m L V : ℝ} (hr : 1≤r) (hm : 0<m) (hL : 0<L) (hmL : L≤m) (hV : 0≤V) :
    let X := Real.sqrt V/m
    let B := m^(r+1)
    Real.sqrt V=m*X ∧ (m*L)^(r-1)*V=B*L^(r-1)*X^2 ∧
      (m/L)^(r-1)*V=B*L^(1-r)*X^2 ∧ V≤B*L^(1-r)*X^2 := by
  let X := Real.sqrt V/m
  let B := m^(r+1)
  have root : Real.sqrt V=m*X := by dsimp only [X]; rw [mul_comm m,div_mul_cancel₀ _ hm.ne']
  have sq : V=m^2*X^2 := by
    have h := congrArg (fun x : ℝ ↦ x^2) root
    rw [Real.sq_sqrt hV,mul_pow] at h
    exact h
  have powers : m^(r-1)*m^2=B := by
    rw [← Real.rpow_two,← Real.rpow_add hm,show r-1+2=r+1 by ring]
  have lower : (m*L)^(r-1)*V=B*L^(r-1)*X^2 := by
    rw [Real.mul_rpow hm.le hL.le,sq,← powers]
    ring
  have upper : (m/L)^(r-1)*V=B*L^(1-r)*X^2 := by
    rw [Real.div_rpow hm.le hL.le,sq,← powers,show 1-r=-(r-1) by ring,Real.rpow_neg hL.le]
    ring
  have scale : 1≤(m/L)^(r-1) := by
    have h := Real.rpow_le_rpow (show 0≤(1:ℝ) by norm_num) ((one_le_div hL).2 hmL) (sub_nonneg.mpr hr)
    simpa only [Real.one_rpow] using h
  have h := mul_le_mul_of_nonneg_right scale hV
  rw [one_mul,upper] at h
  exact ⟨root,lower,upper,h⟩


end HlawkaDualHalfTiltedNormalizedMoments

end

section

open Finset
open scoped BigOperators

namespace HlawkaDualHalfTiltedCovariance

set_option autoImplicit false

theorem covariance_bound {ι : Type*} [Fintype ι] (a b d : ι → ℝ) (c S : ℝ)
    (ha : ∀ i,0≤a i) (hMean : ∑ i,a i*d i=0)
    (hCenter : ∑ i,a i*(b i-c)^2≤S) :
    |∑ i,a i*(b i*d i)|≤Real.sqrt S*Real.sqrt (∑ i,a i*(d i)^2) := by
  let x i := a i*(b i-c)^2
  let y i := a i*(d i)^2
  have hx (i : ι) : 0≤x i := mul_nonneg (ha i) (sq_nonneg _)
  have hy (i : ι) : 0≤y i := mul_nonneg (ha i) (sq_nonneg _)
  have align (i : ι) : Real.sqrt (x i)*Real.sqrt (y i)=|a i*((b i-c)*d i)| := by
    rw [← Real.sqrt_mul (hx i),show x i*y i=(a i*((b i-c)*d i))^2 by dsimp [x,y]; ring,
      Real.sqrt_sq_eq_abs]
  have centered : (∑ i,a i*((b i-c)*d i))=∑ i,a i*(b i*d i) := by
    simp_rw [sub_mul,mul_sub]
    rw [sum_sub_distrib]
    have vanishes : (∑ i, a i*(c*d i))=0 := by
      simp_rw [mul_left_comm (a _) c]
      rw [← mul_sum,hMean,mul_zero]
    rw [vanishes,sub_zero]
  rw [← centered]
  calc
    _ ≤ ∑ i, |a i*((b i-c)*d i)| := abs_sum_le_sum_abs _ _
    _ = ∑ i, Real.sqrt (x i)*Real.sqrt (y i) := sum_congr rfl (fun i _ ↦ (align i).symm)
    _ ≤ Real.sqrt (∑ i,x i)*Real.sqrt (∑ i,y i) := Real.sum_sqrt_mul_sqrt_le univ hx hy
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hCenter) (Real.sqrt_nonneg _)

noncomputable def slope (x : ℝ) : ℝ := (x-1/3)/(1-x)

private theorem slope_sub {x y : ℝ} (hx : x<1) (hy : y<1) :
    slope y-slope x=(2/3)*(y-x)/((1-y)*(1-x)) := by
  unfold slope
  field_simp [(sub_pos.mpr hx).ne',(sub_pos.mpr hy).ne']
  ring

theorem slope_mono {x y : ℝ} (h : x≤y) (hy : y<1) : slope x≤slope y := by
  apply sub_nonneg.mp
  rw [slope_sub (lt_of_le_of_lt h hy) hy]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
    (mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr (h.trans hy.le)))

theorem weighted_center_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ)
    (ha : ∀ i,0≤a i) (mass : ∑ i,a i=1) (k : ι) (lo hi : ℝ)
    (edge : b k=hi) (range : ∀ i,lo≤b i ∧ b i≤hi) (heavy : 1/2≤a k) :
    let c := a k*hi+(1-a k)*lo
    (∑ i,a i*(b i-c)^2)≤a k*(1-a k)*(hi-lo)^2 := by
  let c := a k*hi+(1-a k)*lo
  let span := hi-lo
  have hK : k∈(univ : Finset ι) := mem_univ k
  have other : (∑ i ∈ univ.erase k,a i)=1-a k := by
    have eq := sum_erase_add univ a hK
    rw [mass] at eq
    linarith only [eq]
  have spanPos : 0≤span := sub_nonneg.mpr ((range k).1.trans (range k).2)
  have absBound (i : ι) : |b i-c|≤a k*span := by
    apply abs_le.2
    constructor
    · dsimp only [c,span]
      linarith only [(range i).1]
    · have diff := mul_nonneg (show 0≤2*a k-1 by linarith only [heavy]) spanPos
      dsimp only [c,span] at *
      nlinarith only [(range i).2,diff]
  have each (i : ι) : a i*(b i-c)^2≤a i*(a k*span)^2 := by
    apply mul_le_mul_of_nonneg_left _ (ha i)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (b i-c)) (absBound i) 2
  have tail : (∑ i ∈ univ.erase k,a i*(b i-c)^2)≤(1-a k)*(a k*span)^2 := by
    calc
      _ ≤ ∑ i ∈ univ.erase k,a i*(a k*span)^2 := sum_le_sum (fun i _ ↦ each i)
      _ = _ := by rw [← sum_mul,other]
  have atK : b k-c=(1-a k)*span := by rw [edge]; dsimp only [c,span]; ring
  change (∑ i,a i*(b i-c)^2)≤a k*(1-a k)*span^2
  rw [← sum_erase_add univ (fun i ↦ a i*(b i-c)^2) hK,atK]
  nlinarith only [tail]

private theorem slope_factor_mono {η t m : ℝ} (hη : 0≤η) (ht : η≤t) (h : t≤m) (hm : m<1) :
    t*(1-t)*(slope t-slope η)^2≤m*(1-m)*(slope m-slope η)^2 := by
  have e := (ht.trans h).trans_lt hm
  have factor_eq {x : ℝ} (hₓ : x<1) :
      x*(1-x)*(slope x-slope η)^2=((4:ℝ)/9*x*(x-η)^2)/((1-x)*(1-η)^2) := by
    rw [slope_sub e hₓ]
    field_simp [(sub_pos.mpr hₓ).ne',(sub_pos.mpr e).ne'] <;> ring
  rw [factor_eq (h.trans_lt hm),factor_eq hm]
  have hBase : 0≤t-η := sub_nonneg.mpr ht
  have hT : 0≤t := hη.trans ht
  have factors := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4/9)
  have sq := pow_le_pow_left₀ hBase (sub_le_sub_right h η) 2
  have num : (4:ℝ)/9*t*(t-η)^2≤4/9*m*(m-η)^2 :=
    mul_le_mul factors sq (sq_nonneg _) (mul_nonneg (by norm_num) (hT.trans h))
  have num₀ : 0≤(4:ℝ)/9*t*(t-η)^2 := mul_nonneg (mul_nonneg (by norm_num) hT) (sq_nonneg _)
  have den : 0<(1-m)*(1-η)^2 := mul_pos (sub_pos.mpr hm) (pow_pos (sub_pos.mpr e) 2)
  have cross : (1-m)*(1-η)^2≤(1-t)*(1-η)^2 :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (sq_nonneg (1-η))
  exact div_le_div₀ (num₀.trans num) num den cross

theorem exists_slope_center {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι→ℝ) {η m S : ℝ}
    (hη : 0≤η) (hm : m<1)
    (hRange : ∀ i,η≤a i ∧ a i≤m) (mass : ∑ i,a i=1)
    (small : (slope (1/2)-slope η)^2/4≤S)
    (large : m*(1-m)*(slope m-slope η)^2≤S) :
    ∃ c : ℝ, (∑ i,a i*(slope (a i)-c)^2)≤S := by
  classical
  obtain ⟨k,hK,maximal⟩ := exists_max_image (univ : Finset ι) a univ_nonempty
  have maximum (i : ι) : a i≤a k := maximal i (mem_univ i)
  have positive (i : ι) : 0≤a i := hη.trans (hRange i).1
  have lower (i : ι) : slope η≤slope (a i) := slope_mono (hRange i).1 ((hRange i).2.trans_lt hm)
  by_cases heavy : 1/2≤a k
  · have upper (i : ι) : slope (a i)≤slope (a k) := slope_mono (maximum i) ((hRange k).2.trans_lt hm)
    have h := weighted_center_bound a (fun i ↦ slope (a i)) positive mass k (slope η) (slope (a k))
      rfl (fun i ↦ ⟨lower i,upper i⟩) heavy
    exact ⟨_,h.trans ((slope_factor_mono hη (hRange k).1 (hRange k).2 hm).trans large)⟩
  · let low := slope η
    let high := slope (1/2)
    let c := (low+high)/2
    have upper (i : ι) : slope (a i)≤high :=
      slope_mono ((maximum i).trans (le_of_not_ge heavy)) (by norm_num)
    have each (i : ι) : a i*(slope (a i)-c)^2≤a i*((high-low)/2)^2 := by
      have bound : |slope (a i)-c|≤(high-low)/2 := abs_le.2
        ⟨by dsimp only [c]; linarith only [lower i],by dsimp only [c]; linarith only [upper i]⟩
      apply mul_le_mul_of_nonneg_left _ (positive i)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (slope (a i)-c)) bound 2
    refine ⟨c,?_⟩
    calc
      _ ≤ ∑ i,a i*((high-low)/2)^2 := sum_le_sum (fun i _ ↦ each i)
      _ = (slope (1/2)-slope η)^2/4 := by rw [← sum_mul,mass,one_mul]; dsimp only [low,high]; ring
      _ ≤ S := small


end HlawkaDualHalfTiltedCovariance

end

section

open Set HlawkaTwoPlusTwo HlawkaDualInterpolation

namespace HlawkaDualTwoLightPower

set_option autoImplicit false

noncomputable def divergence (p b h : ℝ) : ℝ :=
  |b+h|^p-|b|^p-p*signedPower (p-1) b*h

private theorem line_deriv {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ |b+h*x|^p) (p*h*signedPower (p-1) (b+h*t)) t := by
  have hFun : powPerspective p 1 0 b h = (fun x : ℝ ↦ |b+h*x|^p) := by
    funext x
    simp [powPerspective]
  have d := powPerspective_hasDerivAt p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa [powPerspectiveDeriv] using d

private theorem line_deriv2 {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) (p*(p-1)*h^2*|b+h*t|^(p-2)) t := by
  have hFun : powPerspectiveDeriv p 1 0 b h = (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) := by
    funext x
    simp [powPerspectiveDeriv]
  have d := powPerspective_hasDerivAt2 p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa using d

theorem divergence_nonneg {p b h : ℝ} (hp : 2<p) : 0≤divergence p b h := by
  have hT := powPerspective_tangent (p := p) (a := 1) (b := 0) (x := b) (v := h) (s := 1)
    hp zero_le_one (by intro t _; norm_num)
  simp [powPerspective,powPerspectiveDeriv] at hT
  unfold divergence
  nlinarith only [hT]

theorem divergence_upper_of_endpoints {p b h R : ℝ} (hp : 2<p)
    (hStart : |b|≤R) (hEnd : |b+h|≤R) :
    divergence p b h≤(p*(p-1)/2)*h^2*R^(p-2) := by
  let M := p*(p-1)*h^2*R^(p-2)
  have continuous : ContinuousOn (fun x : ℝ ↦ |b+h*x|^p) (Icc 0 1) :=
    fun _ _ ↦ (line_deriv hp).continuousAt.continuousWithinAt
  have bound (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      p*(p-1)*h^2*|b+h*x|^(p-2)≤M := by
    have ht := interior_subset hx
    have ab : |b+h*x|≤R := calc
      _ = |(1-x)*b+x*(b+h)| := by congr 1; ring
      _ ≤ |(1-x)*b|+|x*(b+h)| := abs_add_le ..
      _ = (1-x)*|b|+x*|b+h| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      _ ≤ (1-x)*R+x*R := add_le_add (mul_le_mul_of_nonneg_left hStart (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hEnd ht.1)
      _ = R := by ring
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ab (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
  have hT := upper_taylor_of_second_derivative (s := (1:ℝ)) (M := M) zero_le_one
    continuous (line_deriv (b := b) (h := h) (t := 0) hp)
    (fun t _ ↦ (line_deriv (t := t) hp).hasDerivWithinAt)
    (fun t _ ↦ (line_deriv2 (t := t) hp).hasDerivWithinAt) bound
  simp only [mul_one,mul_zero,add_zero,one_pow,one_mul] at hT
  unfold divergence
  dsimp [M] at hT
  linarith only [hT,show p*h*signedPower (p-1) b=p*signedPower (p-1) b*h by ring,
    show p*(p-1)*h^2*R^(p-2)/2=(p*(p-1)/2)*h^2*R^(p-2) by ring]

theorem divergence_upper {p b h : ℝ} (hp : 2<p) :
    divergence p b h≤(p*(p-1)/2)*h^2*(|b|+|h|)^(p-2) :=
  divergence_upper_of_endpoints hp (le_add_of_nonneg_right (abs_nonneg h)) (abs_add_le ..)

private theorem nonnegative_align {p b h : ℝ} (hp : 2<p) (hb : 0≤b) (hh : 0≤h) :
    h^2*(|b|+|h|)^(p-2)≤divergence p b h := by
  let C := h^2*(b+h)^(p-2)
  let F (x : ℝ) := |b+h*x|^p-C*x^p
  let D (x : ℝ) := p*h*signedPower (p-1) (b+h*x)-C*(p*x^(p-1))
  let DD (x : ℝ) := p*(p-1)*h^2*|b+h*x|^(p-2)-C*(p*(p-1)*x^(p-2))
  have d (t : ℝ) : HasDerivAt F (D t) t :=
    (line_deriv hp).sub ((Real.hasDerivAt_rpow_const (Or.inr (by linarith))).const_mul C)
  have dd (t : ℝ) : HasDerivAt D (DD t) t := by
    have hpower := Real.hasDerivAt_rpow_const (x := t) (p := p-1) (Or.inr (by linarith))
    have raw := (line_deriv2 (p := p) (b := b) (h := h) (t := t) hp).sub ((hpower.const_mul p).const_mul C)
    rw [show p-1-1=p-2 by ring] at raw
    convert raw using 1 <;> first | rfl | (dsimp only [DD]; ring)
  have bound (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) : -DD x≤0 := by
    obtain ⟨hx0,hx1⟩ := interior_subset hx
    have hrel : x*(b+h)≤ |b+h*x| := by
      rw [abs_of_nonneg (add_nonneg hb (mul_nonneg hh hx0))]
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr hx1)]
    have gap := Real.rpow_le_rpow (mul_nonneg hx0 (add_nonneg hb hh)) hrel (by linarith : 0≤p-2)
    rw [Real.mul_rpow hx0 (add_nonneg hb hh)] at gap
    have scaled := mul_le_mul_of_nonneg_left gap
      (mul_nonneg (mul_nonneg (by linarith : 0≤p) (by linarith : 0≤p-1)) (sq_nonneg h))
    dsimp [DD,C]
    nlinarith only [scaled]
  have hT := upper_taylor_of_second_derivative (s := (1:ℝ)) (M := 0) zero_le_one
    (fun t _ ↦ (d t).neg.continuousAt.continuousWithinAt) (d 0).neg
    (fun t _ ↦ (d t).neg.hasDerivWithinAt) (fun t _ ↦ (dd t).neg.hasDerivWithinAt) bound
  simp [F,D,Real.zero_rpow (by linarith : p≠0),Real.zero_rpow (by linarith : p-1≠0)] at hT
  rw [abs_of_nonneg hb,abs_of_nonneg hh]
  change C≤divergence p b h
  unfold divergence
  nlinarith only [hT]

theorem divergence_aligned_lower {p b h : ℝ} (hp : 2<p) (hAlign : 0≤b*h) :
    h^2*(|b|+|h|)^(p-2)≤divergence p b h := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have hh : h≤0 := by
      by_contra! hbad
      exact (not_lt_of_ge hAlign) (mul_neg_of_neg_of_pos hb hbad)
    have hT := nonnegative_align hp (neg_nonneg.mpr hb.le) (neg_nonneg.mpr hh)
    have hSigned : signedPower (p-1) (-b)=-signedPower (p-1) b := by
      rw [signedPower_of_nonpos (by linarith : 0<p-1) hb.le]
      simp [signedPower,neg_nonneg.mpr hb.le]
    have hNeg : divergence p (-b) (-h)=divergence p b h := by
      unfold divergence
      rw [← neg_add,abs_neg,abs_neg,hSigned]
      ring
    rw [hNeg,abs_neg,abs_neg,neg_sq] at hT
    exact hT
  · subst b
    rw [divergence,abs_zero,zero_add,zero_add,Real.zero_rpow (by linarith : p≠0)]
    have hSigned : signedPower (p-1) (0:ℝ)=0 := by
      simp [signedPower,Real.zero_rpow (by linarith : p-1≠0)]
    rw [hSigned,mul_zero,zero_mul,sub_zero,sub_zero,← sq_abs,← Real.rpow_two]
    rcases eq_or_lt_of_le (abs_nonneg h) with h0 | h0
    · rw [← h0,Real.zero_rpow (by norm_num : (2:ℝ)≠0),zero_mul,
        Real.zero_rpow (by linarith : p≠0)]
    · rw [← Real.rpow_add h0,show (2:ℝ)+(p-2)=p by ring]
  · have hh : 0≤h := by
      by_contra! hbad
      exact (not_lt_of_ge hAlign) (mul_neg_of_pos_of_neg hb hbad)
    exact nonnegative_align hp hb.le hh

private theorem power_quadratic_envelope {p z : ℝ} (hp : 2<p) (hz : 0≤z) :
    z^2≤1-2/p+(2/p)*z^p := by
  have ppos : 0<p := by linarith
  have weight : 0≤1-2/p := sub_nonneg.mpr ((div_le_iff₀ ppos).2 (by linarith))
  have amgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1-2/p) (w₂ := 2/p) (p₁ := 1) (p₂ := z^p) weight (by positivity)
    zero_le_one (Real.rpow_nonneg hz p) (by ring)
  rw [Real.one_rpow,one_mul,← Real.rpow_mul hz,
    show p*(2/p)=2 by field_simp [ppos.ne'],Real.rpow_two,mul_one] at amgm
  exact amgm

theorem maximum_quadratic_minus_power {p A B t : ℝ} (hp : 2<p)
    (hA : 0<A) (hB : 0<B) (ht : 0≤t) :
    A*t^2-B*t^p≤(1-2/p)*A*(2*A/(p*B))^(2/(p-2)) := by
  have ppos : 0<p := by linarith
  have rpos : 0<p-2 := by linarith
  let base := 2*A/(p*B)
  let T := base^(1/(p-2))
  have hbase : 0<base := by dsimp [base]; positivity
  have hT : 0<T := Real.rpow_pos_of_pos hbase _
  have hCritical : T^(p-2)=base := by
    dsimp [T]
    rw [← Real.rpow_mul hbase.le,show (1/(p-2))*(p-2)=1 by field_simp [rpos.ne'],Real.rpow_one]
  have hpSplit : T^p=T^2*T^(p-2) := by
    rw [← Real.rpow_two,← Real.rpow_add hT,show (2:ℝ)+(p-2)=p by ring]
  have coeff : B*T^p=(2/p)*A*T^2 := by
    rw [hpSplit,hCritical]
    dsimp [base]
    field_simp [ppos.ne',hB.ne']
  have hT2 : T^2=base^(2/(p-2)) := by
    rw [← Real.rpow_two,show T=base^(1/(p-2)) from rfl,← Real.rpow_mul hbase.le]
    congr 1
    ring
  let z := t/T
  have hz : 0≤z := div_nonneg ht hT.le
  have htEq : t=T*z := by dsimp [z]; field_simp [hT.ne']
  have htSq : t^2=T^2*z^2 := by rw [htEq,mul_pow]
  have htPow : t^p=T^p*z^p := by rw [htEq,Real.mul_rpow hT.le hz]
  have sub := power_quadratic_envelope hp hz
  calc
    _ = (A*T^2)*(z^2-(2/p)*z^p) := by
      rw [htSq,htPow,show B*(T^p*z^p)=(B*T^p)*z^p by ring,coeff]
      ring
    _ ≤ (A*T^2)*(1-2/p) :=
      mul_le_mul_of_nonneg_left (by linarith only [sub]) (mul_nonneg hA.le (sq_nonneg T))
    _ = _ := by rw [hT2]; ring


end HlawkaDualTwoLightPower

end

section

open Finset HlawkaTwoPlusTwo HlawkaDualTwoLightPower HlawkaDualHalfTiltedCovariance
open scoped BigOperators

namespace HlawkaDualHalfTiltedRayMoments

set_option autoImplicit false

private theorem tilt_remainder_coeff {a : ℝ} (ha : a<1) :
    (1/3-a)*a/(1-a)^2≤(1/24:ℝ) := by
  have e : (1/3-a)*a/(1-a)^2=(a/(1-a))*(1-2*(a/(1-a)))/3 := by
    field_simp [(sub_pos.mpr ha).ne'] <;> ring
  rw [e]
  nlinarith only [sq_nonneg (a/(1-a)-1/4)]

theorem tilted_pair_moment_lower {p m R S : ℝ} (hp : 2<p)
    (hm : 0≤m) (hmR : m≤R) (a d : Fin 3→ℝ)
    (ha : ∀ i,0≤a i ∧ a i<1) (mass : ∑ i,a i=1) (mean : ∑ i,a i*d i=0)
    (vertices : ∀ i,0≤m-(a i/(1-a i))*d i ∧ m-(a i/(1-a i))*d i≤R)
    (center : ∃ c : ℝ, (∑ i,a i*(slope (a i)-c)^2)≤S) :
    let V := ∑ i,a i*(d i)^2;
    -(p*m^(p-1))*(Real.sqrt S*Real.sqrt V)-(p*(p-1)/48)*R^(p-2)*V ≤
      ∑ i,(a i-1/3)*(m-(a i/(1-a i))*d i)^p := by
  let e i := -(a i/(1-a i))*d i
  let c i := a i-1/3
  let k := p*m^(p-1)
  let V := ∑ i,a i*(d i)^2
  let C := (p*(p-1)/2)*R^(p-2)
  have k₀ : 0≤k := mul_nonneg (by linarith only [hp]) (Real.rpow_nonneg hm _)
  have C₀ : 0≤C := mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hp])
    (by linarith only [hp])) (by norm_num))
    (Real.rpow_nonneg (hm.trans hmR) _)
  have total : ∑ i,c i=0 := by
    simp only [c,Finset.sum_sub_distrib,mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    norm_num
  have hValue (i : Fin 3) : m+e i = m-(a i/(1-a i))*d i := by dsimp only [e]; ring
  have expand (i : Fin 3) : (m+e i)^p=m^p+k*e i+divergence p m (e i) := by
    have he : 0≤m+e i := by rw [hValue]; exact (vertices i).1
    unfold divergence
    rw [abs_of_nonneg hm,abs_of_nonneg he,signedPower,if_pos hm]
    dsimp only [k]
    ring
  have upper (i : Fin 3) : divergence p m (e i)≤C*(e i)^2 := by
    have he : 0≤m+e i := by rw [hValue]; exact (vertices i).1
    have h := divergence_upper_of_endpoints (b := m) (h := e i) (R := R) hp
      (by simpa only [abs_of_nonneg hm] using hmR)
      (by
        calc
          _ = m+e i := abs_of_nonneg he
          _ = _ := hValue i
          _ ≤ R := (vertices i).2)
    simpa only [C,mul_assoc,mul_left_comm,mul_comm] using h
  have remain (i : Fin 3) : -(C/24)*(a i*(d i)^2)≤c i*divergence p m (e i) := by
    by_cases hc : 0≤c i
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg C₀ (by norm_num)))
        (mul_nonneg (ha i).1 (sq_nonneg _))).trans (mul_nonneg hc (divergence_nonneg hp))
    · have h := mul_le_mul_of_nonpos_left (upper i) (le_of_not_ge hc)
      have coeff := mul_le_mul_of_nonneg_right (tilt_remainder_coeff (ha i).2)
        (mul_nonneg C₀ (mul_nonneg (ha i).1 (sq_nonneg (d i))))
      have eq : c i*(C*(e i)^2)=
          -((1/3-a i)*a i/(1-a i)^2)*(C*(a i*(d i)^2)) := by
        dsimp only [c,e]
        field_simp [(sub_pos.mpr (ha i).2).ne'] <;> ring
      rw [eq] at h
      nlinarith only [h,coeff]
  obtain ⟨z,hZ⟩ := center
  have cov := covariance_bound a (fun i ↦ slope (a i)) d z S (fun i ↦ (ha i).1) mean hZ
  have bias : (∑ i,c i*e i)=-(∑ i,a i*(slope (a i)*d i)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [c,e,HlawkaDualHalfTiltedCovariance.slope]
    ring
  have hBias : -(k*(Real.sqrt S*Real.sqrt V))≤k*(∑ i,c i*e i) := by
    rw [bias,mul_neg]
    exact neg_le_neg (mul_le_mul_of_nonneg_left ((le_abs_self _).trans cov) k₀)
  have hRemainder : -(C/24)*V≤∑ i,c i*divergence p m (e i) := by
    rw [show V=∑ i,a i*(d i)^2 by rfl,mul_sum]
    exact sum_le_sum (fun i _ ↦ remain i)
  have hSum : (∑ i,c i*(m+e i)^p)=k*(∑ i,c i*e i)+∑ i,c i*divergence p m (e i) := by
    calc
      _ = ∑ i, ((c i*m^p+k*(c i*e i))+c i*divergence p m (e i)) := by
        apply sum_congr rfl
        intro i _
        rw [expand i]
        ring
      _ = _ := by rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,total,zero_mul,zero_add]
  change -(k)*(Real.sqrt S*Real.sqrt V)-(p*(p-1)/48)*R^(p-2)*V≤_
  calc
    _ = -(k*(Real.sqrt S*Real.sqrt V))+(-(C/24))*V := by dsimp only [C]; ring
    _ ≤ _ := calc
      _ ≤ k*(∑ i,c i*e i)+∑ i,c i*divergence p m (e i) := add_le_add hBias hRemainder
      _ = ∑ i,c i*(m+e i)^p := hSum.symm
      _ = _ := sum_congr rfl (fun i _ ↦ by rw [hValue])


end HlawkaDualHalfTiltedRayMoments

end

section

namespace HlawkaDualHalfTiltedMomentCombination

set_option autoImplicit false

theorem quadratic_nonneg_of_determinant {α β C X δ : ℝ} (hα : 0<α) (det : β^2≤4*α*C) :
    0≤α*X^2-β*δ*X+C*δ^2 := by
  have h := mul_nonneg (sub_nonneg.mpr det) (sq_nonneg δ)
  have cert : 0≤(4*α)*(α*X^2-β*δ*X+C*δ^2) := by
    nlinarith only [h,sq_nonneg (2*α*X-β*δ)]
  exact nonneg_of_mul_nonneg_right cert (by linarith only [hα])

theorem quadratic_nonneg_of_range {α α₀ β C X δ R : ℝ}
    (hX : 0≤X) (hd : 0≤δ) (hβ : 0≤β) (hRadius : X≤R*δ)
    (ha₀ : α₀≤0) (ha : α₀≤α) (endpoint : 0≤α₀*R^2-β*R+C) :
    0≤α*X^2-β*δ*X+C*δ^2 := by
  have hc := mul_nonneg endpoint (sq_nonneg δ)
  have sq := pow_le_pow_left₀ hX hRadius 2
  have hSquare := mul_le_mul_of_nonpos_left sq ha₀
  have hLinear := mul_le_mul_of_nonneg_left hRadius (mul_nonneg hβ hd)
  have hComp := mul_le_mul_of_nonneg_right ha (sq_nonneg X)
  nlinarith only [hc,hSquare,hLinear,hComp]

theorem nonneg_of_tilted_moments {r γ δ B J D T F X J₀ D₀ T₀ σ α β C M : ℝ}
    (hr : 0≤r) (hγ : 0≤γ) (hδ : 0≤δ) (hB : 0≤B) (hX : 0≤X)
    (hJ : r*(r+1)*B*J₀*X^2≤J) (hD : D≤r*(r+1)*B*D₀*X^2)
    (hT : -((r+1)*B)*(σ*X+r*T₀*X^2)≤T)
    (hα : α≤J₀-2*r*δ*(D₀+2*γ*T₀)) (hβ : 4*γ*σ≤β)
    (curvature : 2*(2:ℝ)^r*C≤M)
    (taylor : (2:ℝ)^r*(J+δ*(-2*r*D+4*r*γ*T))+r*(r+1)*(B*M)/2*δ^2≤F)
    (quadratic : 0≤α*X^2-β*δ*X+C*δ^2) : 0≤F := by
  let S := r*(r+1)*B
  have hS : 0≤S := mul_nonneg (mul_nonneg hr (by linarith only [hr])) hB
  have two : 0≤(2:ℝ)^r := Real.rpow_nonneg (by norm_num) _
  have first := mul_le_mul_of_nonneg_left hD (show 0≤2*r*δ by positivity)
  have second := mul_le_mul_of_nonneg_left hT (show 0≤4*r*γ*δ by positivity)
  have combine : S*((J₀-2*r*δ*(D₀+2*γ*T₀))*X^2-(4*γ*σ)*δ*X)≤J+δ*(-2*r*D+4*r*γ*T) := by
    dsimp only [S]
    nlinarith only [hJ,first,second]
  have coef := mul_le_mul_of_nonneg_right hα (sq_nonneg X)
  have cross := mul_le_mul_of_nonneg_right hβ (mul_nonneg hδ hX)
  have scale : S*(α*X^2-β*δ*X)≤J+δ*(-2*r*D+4*r*γ*T) :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [coef,cross]) hS).trans combine
  have scale' := mul_le_mul_of_nonneg_left scale two
  have curve := mul_le_mul_of_nonneg_right curvature (show 0≤(S/2)*δ^2 from
    mul_nonneg (div_nonneg hS (by norm_num)) (sq_nonneg δ))
  have gate := mul_nonneg (mul_nonneg two hS) quadratic
  dsimp only [S] at scale' curve gate
  nlinarith only [scale',curve,gate,taylor]


end HlawkaDualHalfTiltedMomentCombination

end

section

open Finset HlawkaDualHalfTiltedTaylor HlawkaDualHalfTiltedWeightBounds
open HlawkaDualHalfTiltedCovariance
open scoped BigOperators

namespace HlawkaDualHalfTiltedCurvatureBounds

set_option autoImplicit false

theorem pair_mass_lower {η a γ t δmax κ : ℝ} (hη : η<1/3) (ha : η≤a) (ha₁ : a<1)
    (hγ : 0≤γ) (ht : 0≤t) (ht₁ : t≤δmax)
    (hκ : 4*γ*δmax*((1/3-η)/(1-η))≤κ) :
    ((1-κ)/2)*(1-a)≤(1-a)/2+(2*γ*(a-1/3))*t := by
  let b := (1/3-η)/(1-η)
  have b₀ : 0≤b := div_nonneg (sub_nonneg.mpr hη.le) (sub_nonneg.mpr (ha.trans ha₁.le))
  have slopeEq : HlawkaDualHalfTiltedCovariance.slope η=-b := by
    dsimp only [HlawkaDualHalfTiltedCovariance.slope,b]
    ring
  have hSlope : -b≤HlawkaDualHalfTiltedCovariance.slope a := by rw [← slopeEq]; exact slope_mono ha ha₁
  have bound : 4*γ*t*b≤κ := by
    have crossed := mul_le_mul_of_nonneg_right ht₁ (mul_nonneg (by positivity : 0≤4*γ) b₀)
    dsimp only [b] at crossed
    nlinarith only [crossed,hκ]
  have hs := mul_le_mul_of_nonneg_left hSlope (mul_nonneg (by positivity : 0≤4*γ) ht)
  have h : 1-κ≤1+4*γ*t*HlawkaDualHalfTiltedCovariance.slope a := by nlinarith only [bound,hs]
  have scaled := mul_le_mul_of_nonneg_right h (show 0≤(1-a)/2 from
    div_nonneg (sub_nonneg.mpr ha₁.le) (by norm_num))
  have eq : (1+4*γ*t*HlawkaDualHalfTiltedCovariance.slope a)*((1-a)/2)=
      (1-a)/2+(2*γ*(a-1/3))*t := by
    unfold HlawkaDualHalfTiltedCovariance.slope
    field_simp [(sub_pos.mpr ha₁).ne'] <;> ring
  rw [eq] at scaled
  nlinarith only [scaled]

private theorem pair_scale {s z r : ℝ} (hs : 0<s) (hz : 0<z) :
    s^(r+1)*(z*s)^(-r-2)=z^(-r-2)*s⁻¹ := by
  rw [Real.mul_rpow hz.le hs.le]
  calc
    _ = z^(-r-2)*(s^(r+1)*s^(-r-2)) := by ring
    _ = _ := by rw [← Real.rpow_add hs,show r+1+(-r-2)=(-1:ℝ) by ring,Real.rpow_neg_one]

theorem curvature_factor_lower {r γ κ t A B U X Y K V G : ℝ} (hr : 0≤r)
    (hB : 0≤B) (hAB : B≤A) (hK : 0≤K) (hV : 0≤V)
    (hplus : 0<(1/2:ℝ)+t) (hminus : 0<(1/2:ℝ)-t) (ht : 0≤t)
    (upper : (1/2:ℝ)+t≤U) (hκ : κ<1)
    (uPower : X≤U^(-r-2)) (wPower : Y≤(1/2:ℝ)^(-r-2))
    (pairPower : (((1-κ)/2):ℝ)^(-r-2)≤K)
    (a v : Fin 3→ℝ) (ha : ∀ i,a i<1) (hv : ∀ i,0≤v i)
    (pairValues : ∀ i,(v i)^(r+1)≤B*V)
    (pairMass : ∀ i,((1-κ)/2)*(1-a i)≤(1-a i)/2+(2*γ*(a i-1/3))*t)
    (coefficients : (∑ i,coefficientSquare (a i))≤G) :
    B*(X+Y-4*γ^2*K*V*G) ≤ curvatureFactor r A B
      (fun i ↦ (1-a i)^(r+1)*(v i)^(r+1)) (fun i ↦ (1-a i)/2) (fun i ↦ 2*γ*(a i-1/3)) t := by
  let Z := (1-κ)/2
  have hZ : 0<Z := div_pos (sub_pos.mpr hκ) (by norm_num)
  have exp : -r-2≤0 := by linarith only [hr]
  have b₁ : B*X≤A*(1/2+t)^(-r-2) := calc
    _ ≤ B*(1/2+t)^(-r-2) := mul_le_mul_of_nonneg_left
      (uPower.trans (Real.rpow_le_rpow_of_nonpos hplus upper exp)) hB
    _ ≤ _ := mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg hplus.le _)
  have b₂ : B*Y≤B*(1/2-t)^(-r-2) := mul_le_mul_of_nonneg_left
    (wPower.trans (Real.rpow_le_rpow_of_nonpos hminus (by linarith only [ht]) exp)) hB
  have oneMass (i : Fin 3) : 0<1-a i := sub_pos.mpr (ha i)
  have coef₀ (i : Fin 3) : 0≤coefficientSquare (a i) :=
    div_nonneg (sq_nonneg _) (oneMass i).le
  have each (i : Fin 3) : ((1-a i)^(r+1)*(v i)^(r+1))*(2*γ*(a i-1/3))^2*
      ((1-a i)/2+(2*γ*(a i-1/3))*t)^(-r-2)≤
      (B*(4*γ^2*K*V))*coefficientSquare (a i) := by
    have mass₀ := mul_pos hZ (oneMass i)
    have atLeast := pairMass i
    have monotone := Real.rpow_le_rpow_of_nonpos mass₀ atLeast exp
    have prefactor : 0≤((1-a i)^(r+1)*(v i)^(r+1))*(2*γ*(a i-1/3))^2 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (oneMass i).le _) (Real.rpow_nonneg (hv i) _)) (sq_nonneg _)
    have pairProduct : (v i)^(r+1)*Z^(-r-2)≤(B*V)*K :=
      mul_le_mul (pairValues i) pairPower (Real.rpow_nonneg hZ.le _) (mul_nonneg hB hV)
    calc
      _ ≤ ((1-a i)^(r+1)*(v i)^(r+1))*(2*γ*(a i-1/3))^2*(Z*(1-a i))^(-r-2) :=
        mul_le_mul_of_nonneg_left monotone prefactor
      _ = (4*γ^2*coefficientSquare (a i))*((v i)^(r+1)*Z^(-r-2)) := by
        calc
          _ = ((1-a i)^(r+1)*(Z*(1-a i))^(-r-2))*((v i)^(r+1)*(2*γ*(a i-1/3))^2) := by ring
          _ = _ := by rw [pair_scale (oneMass i) hZ]; unfold coefficientSquare; ring
      _ ≤ (B*(4*γ^2*K*V))*coefficientSquare (a i) := by
        have h := mul_le_mul_of_nonneg_left pairProduct
          (mul_nonneg (show 0≤4*γ^2 by positivity) (coef₀ i))
        nlinarith only [h]
  have loss : (∑ i, ((1-a i)^(r+1)*(v i)^(r+1))*(2*γ*(a i-1/3))^2*
      ((1-a i)/2+(2*γ*(a i-1/3))*t)^(-r-2))≤(B*(4*γ^2*K*V))*G := by
    calc
      _ ≤ ∑ i,(B*(4*γ^2*K*V))*coefficientSquare (a i) := sum_le_sum (fun i _ ↦ each i)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left coefficients (by positivity)
  unfold curvatureFactor
  nlinarith only [b₁,b₂,loss]


end HlawkaDualHalfTiltedCurvatureBounds

end

section

open Set HlawkaDualHalfTiltedUnit HlawkaDualHalfTiltedPositiveRays
open HlawkaDualHalfTiltedWeightBounds HlawkaDualHalfTiltedCovariance
open HlawkaDualHalfTiltedNormalizedMoments HlawkaDualHalfTiltedRayMoments
open HlawkaDualHalfTiltedMomentTaylor HlawkaDualHalfTiltedMomentCombination
open HlawkaDualHalfTiltedCurvatureBounds
open scoped BigOperators

namespace HlawkaDualHalfTiltedNearEqual

set_option autoImplicit false
set_option maxHeartbeats 0

theorem near_equal_moment {r η L δ γ κ S G X₀ Y₀ K V₀ α β C : ℝ}
    (hr : 1<r) (hη : 0<η) (hη₁ : η<1/3) (hL : 0<L)
    (hd : 0≤δ) (hdHalf : δ<1/2) (hγ : 0≤γ) (hκ : κ<1)
    (hMassShift : 4*γ*δ*((1/3-η)/(1-η))≤κ)
    (a z : Fin 3→ℝ) (weights : ∀ i,η≤a i) (mass : ∑ i,a i=1) (positive : ∀ i,z i∈Icc L 1)
    (smallVariance : (HlawkaDualHalfTiltedCovariance.slope (1/2)-HlawkaDualHalfTiltedCovariance.slope η)^2/4≤S)
    (largeVariance : (1-2*η)*(1-(1-2*η))*
      (HlawkaDualHalfTiltedCovariance.slope (1-2*η)-HlawkaDualHalfTiltedCovariance.slope η)^2≤S)
    (coefficients : 2*coefficientSquare η+coefficientSquare (1-2*η)≤G)
    (leftPower : X₀≤(1/2+δ)^(-r-2)) (rightPower : Y₀≤(1/2:ℝ)^(-r-2))
    (hK : 0≤K) (hV₀ : 0≤V₀) (pairPower : (((1-κ)/2):ℝ)^(-r-2)≤K)
    (lightPower : L^(-(r+1))≤V₀)
    (hα : α≤(η/(1-η))/2*L^(r-1)-r*δ*L^(1-r)*(1+γ/12))
    (hβ : 4*γ*Real.sqrt S≤β)
    (hC : 2*(2:ℝ)^r*C≤X₀+Y₀-4*γ^2*K*V₀*G)
    (quadratic : ∀ x : ℝ, 0≤x → x≤(1-L)/(2*L) → 0≤α*x^2-β*δ*x+C*δ^2) :
    TiltMoment (r+1) γ (1/2-δ) a z := by
  let m := average a z
  let A := ∑ i,a i*(z i)^(r+1)
  let B := m^(r+1)
  let v := pairAverage a z
  let P := ∑ i,(1-a i)*(v i)^(r+1)
  let T := ∑ i,(a i-1/3)*(v i)^(r+1)
  let V := ∑ i,a i*(z i-m)^2
  let X := Real.sqrt V/m
  let M := X₀+Y₀-4*γ^2*K*V₀*G
  have hr₀ : 0≤r := zero_le_one.trans hr.le
  have hweight (i : Fin 3) : 0<a i ∧ a i<1 :=
    ⟨hη.trans_le (weights i),(weight_upper_of_min a weights mass i).trans_lt (by linarith only [hη])⟩
  have hm : L≤m ∧ m≤1 := average_bounds a z (fun i ↦ (hweight i).1.le) mass positive
  have hm₀ : 0<m := hL.trans_le hm.1
  have hB : 0≤B := Real.rpow_nonneg hm₀.le _
  have hz (i : Fin 3) : 0≤z i := hL.le.trans (positive i).1
  have hv (i : Fin 3) : L≤v i ∧ v i≤1 :=
    pairAverage_bounds a z (fun i ↦ ⟨(hweight i).1.le,(hweight i).2⟩) mass positive i
  have normal : (1:ℝ)≤m/L := (one_le_div hL).2 hm.1
  have hV : 0≤V := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hweight i).1.le (sq_nonneg _))
  have hX : 0≤X := div_nonneg (Real.sqrt_nonneg _) hm₀.le
  have hL₁ : L≤1 := hm.1.trans hm.2
  have varBound : V≤(1-L)^2/4 := bounded_weighted_variance a z (fun i ↦ (hweight i).1.le) mass positive
  have rootBound : Real.sqrt V≤(1-L)/2 :=
    (Real.sqrt_le_left (div_nonneg (sub_nonneg.mpr hL₁) (by norm_num))).2 (by nlinarith only [varBound])
  have radius : X≤(1-L)/(2*L) := by
    calc
      _ ≤ ((1-L)/2)/m := div_le_div_of_nonneg_right rootBound hm₀.le
      _ ≤ ((1-L)/2)/L := div_le_div_of_nonneg_left (div_nonneg (sub_nonneg.mpr hL₁) (by norm_num)) hL hm.1
      _ = _ := by ring
  have hAB : B≤A := by
    have h := (convexOn_rpow (p := r+1) (by linarith only [hr])).map_sum_le
      (fun i _ ↦ (hweight i).1.le) mass (fun i _ ↦ show z i∈Ici (0:ℝ) from hz i)
    simpa only [A,B,m,average,smul_eq_mul] using h
  obtain ⟨hRoot,hLower,hUpper,hVarUpper⟩ := variance_rescale hr.le hm₀ hL hm.1 hV
  have rayBand (i : Fin 3) : z i∈Icc (m*L) 1 :=
    ⟨(mul_le_of_le_one_left hL.le hm.2).trans (positive i).1,(positive i).2⟩
  obtain ⟨jRaw,dRaw⟩ := contrast_bounds (p := r+1) (by linarith only [hr]) (mul_nonneg hm₀.le hL.le)
    hη a z weights mass rayBand
  change (η/(1-η))*((r+1)*(r+1-1)/2)*(m*L)^(r+1-2)*V≤A+B-P at jRaw
  change A-B≤((r+1)*(r+1-1)/2)*V at dRaw
  rw [show r+1-1=r by ring,show r+1-2=r-1 by ring] at jRaw
  rw [show r+1-1=r by ring] at dRaw
  have J : r*(r+1)*B*((η/(1-η))/2*L^(r-1))*X^2≤A+B-P := by
    have scale : (m*L)^(r-1)*V=B*L^(r-1)*X^2 := hLower
    calc
      _ = (η/(1-η))*((r+1)*r/2)*((m*L)^(r-1)*V) := by rw [scale]; ring
      _ ≤ _ := by nlinarith only [jRaw]
  have D : A-B≤r*(r+1)*B*(L^(1-r)/2)*X^2 := by
    have h := mul_le_mul_of_nonneg_left hVarUpper
      (show 0≤((r+1)*r/2) from div_nonneg (mul_nonneg (by linarith only [hr]) (by linarith only [hr])) (by norm_num))
    change ((r+1)*r/2)*V≤((r+1)*r/2)*(B*L^(1-r)*X^2) at h
    nlinarith only [h,dRaw]
  have center := exists_slope_center a hη.le (by linarith only [hη] : 1-2*η<1)
    (fun i ↦ ⟨weights i,weight_upper_of_min a weights mass i⟩) mass smallVariance largeVariance
  have vBound (i : Fin 3) : 0≤m-(a i/(1-a i))*(z i-m) ∧ m-(a i/(1-a i))*(z i-m)≤m/L := by
    have e : v i=m-(a i/(1-a i))*(z i-m) := pairAverage_sub a z i (hweight i).2
    rw [← e]
    exact ⟨hL.le.trans (hv i).1,(hv i).2.trans normal⟩
  have pairMoment := tilted_pair_moment_lower (p := r+1) (by linarith only [hr]) hm₀.le
    ((le_div_iff₀ hL).2 (mul_le_of_le_one_right hm₀.le hL₁)) a (fun i ↦ z i-m)
    (fun i ↦ ⟨(hweight i).1.le,(hweight i).2⟩) mass (weighted_deviations_centered a z mass) vBound center
  have Teq : T=∑ i,(a i-1/3)*(m-(a i/(1-a i))*(z i-m))^(r+1) := by
    have e (i : Fin 3) : pairAverage a z i=m-(a i/(1-a i))*(z i-m) := pairAverage_sub a z i (hweight i).2
    dsimp only [T,v]
    simp_rw [e]
  have raw : -((r+1)*m^r)*(Real.sqrt S*Real.sqrt V)-((r+1)*r/48)*(m/L)^(r-1)*V≤T := by
    rw [Teq]
    simpa only [show r+1-1=r by ring,show r+1-2=r-1 by ring] using pairMoment
  have powerWithRoot : m^r*Real.sqrt V=B*X := by
    have e : m^r*m=B := by
      calc
        _ = m^r*m^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hm₀]
    have sq : Real.sqrt V=m*X := hRoot
    rw [sq,← mul_assoc,e]
  have tFirst : ((r+1)*m^r)*(Real.sqrt S*Real.sqrt V)=((r+1)*B)*(Real.sqrt S*X) := by
    calc
      _ = (r+1)*Real.sqrt S*(m^r*Real.sqrt V) := by ring
      _ = _ := by rw [powerWithRoot]; ring
  have tSecond : ((r+1)*r/48)*(m/L)^(r-1)*V=((r+1)*B)*(r*(L^(1-r)/48)*X^2) := by
    have e : (m/L)^(r-1)*V=B*L^(1-r)*X^2 := hUpper
    calc
      _ = ((r+1)*r/48)*((m/L)^(r-1)*V) := by ring
      _ = _ := by rw [e]; ring
  have Tbound : -((r+1)*B)*(Real.sqrt S*X+r*(L^(1-r)/48)*X^2)≤T := by nlinarith only [raw,tFirst,tSecond]
  have vPower (i : Fin 3) : (v i)^(r+1)≤B*V₀ := by
    have positivePower := Real.rpow_le_rpow (hL.le.trans (hv i).1) ((hv i).2.trans normal)
      (show 0≤r+1 by linarith only [hr])
    have eq : (m/L)^(r+1)=B*L^(-(r+1)) := by rw [Real.div_rpow hm₀.le hL.le,Real.rpow_neg hL.le,div_eq_mul_inv]
    rw [eq] at positivePower
    exact positivePower.trans (mul_le_mul_of_nonneg_left lightPower hB)
  have hPairMass (i : Fin 3) (t : ℝ) (ht : t∈Icc 0 δ) :
      ((1-κ)/2)*(1-a i)≤(1-a i)/2+(2*γ*(a i-1/3))*t :=
    pair_mass_lower hη₁ (weights i) (hweight i).2 hγ ht.1 ht.2 hMassShift
  have hG := (coefficient_square_sum hη hη₁ a weights mass).trans coefficients
  have hCurv (t : ℝ) (ht : t∈Icc 0 δ) : B*M≤HlawkaDualHalfTiltedTaylor.curvatureFactor r A B
      (fun i ↦ (1-a i)^(r+1)*(v i)^(r+1)) (fun i ↦ (1-a i)/2) (fun i ↦ 2*γ*(a i-1/3)) t :=
    curvature_factor_lower hr₀ hB hAB hK hV₀ (by linarith only [ht.1]) (by linarith only [ht.2,hdHalf])
      ht.1 (by linarith only [ht.2]) hκ leftPower rightPower pairPower a v (fun i ↦ (hweight i).2)
      (fun i ↦ hL.le.trans (hv i).1) vPower (fun i ↦ hPairMass i t ht) hG
  have hPositive (i : Fin 3) (t : ℝ) (ht : t∈Icc 0 δ) : 0<(1-a i)/2+2*γ*(a i-1/3)*t :=
    (mul_pos (div_pos (sub_pos.mpr hκ) (by norm_num)) (sub_pos.mpr (hweight i).2)).trans_le (hPairMass i t ht)
  have taylor := tilted_moment_lower_taylor hr₀ hd hdHalf a v (fun i ↦ (hweight i).2) hPositive hCurv
  apply moment_of_positive_gap hd a z hweight hz (fun i ↦ hL.le.trans (hv i).1)
  apply nonneg_of_tilted_moments hr₀ hγ hd hB hX J D Tbound _ hβ hC _ (quadratic X hX radius)
  · nlinarith only [hα]
  · simpa only [A,B,P,T,v,M,m,sub_eq_add_neg,add_assoc] using taylor


end HlawkaDualHalfTiltedNearEqual

end

section

open Set HlawkaSchatten.DiagonalRealBundle HlawkaDualHalfTiltedUnit
open HlawkaDualHalfTiltedNearEqual HlawkaDualHalfTiltedMomentCombination
open HlawkaDualHalfTiltedWeightBounds
open scoped BigOperators

namespace HlawkaDualHalfTiltedMinSixNearEqual

set_option autoImplicit false

private theorem inverse_power {x r : ℝ} (hx : 0≤x) : (1/x)^(-r)=x^r := by
  rw [one_div,Real.inv_rpow hx,Real.rpow_neg hx,inv_inv]

private theorem upper_two {r : ℝ} (hr : r≤7/4) : (2:ℝ)^r≤27/8 := by
  have exactBound : (2:ℝ)^(7/4:ℝ)≤27/8 :=
    rpow_le_of_pow_le (x := 2) (X := 27/8) (by norm_num) (by norm_num) 7 4 (by norm_num) (by norm_num)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hr).trans exactBound

private theorem lower_heavy {r : ℝ} (hr : (17/10:ℝ)≤r) : (1299/100:ℝ)≤(1/2:ℝ)^(-r-2) := by
  have exactBound : (1299/100:ℝ)≤(2:ℝ)^(37/10:ℝ) :=
    le_rpow_of_pow_le (x := 2) (X := 1299/100) (by norm_num) 37 10 (by norm_num) (by norm_num)
  rw [show -r-2=-(r+2) by ring,inverse_power (by norm_num : (0:ℝ)≤2)]
  exact exactBound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith only [hr]))

private theorem lower_light {r δ : ℝ} (hr : (17/10:ℝ)≤r) (hd : 0≤δ) (hδ : δ≤3/200) :
    (23/2:ℝ)≤(1/2+δ)^(-r-2) := by
  have exactBound : (23/2:ℝ)≤(200/103:ℝ)^(37/10:ℝ) :=
    le_rpow_of_pow_le (x := 200/103) (X := 23/2) (by norm_num) 37 10 (by norm_num) (by norm_num)
  calc
    _ ≤ (200/103:ℝ)^(37/10:ℝ) := exactBound
    _ ≤ (200/103:ℝ)^(r+2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hr])
    _ = (103/200:ℝ)^(-r-2) := by
      rw [show (103/200:ℝ)=1/(200/103) by norm_num,show -r-2=-(r+2) by ring,
        inverse_power (by norm_num : (0:ℝ)≤200/103)]
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith only [hd]) (by linarith only [hδ]) (by linarith only [hr])

private theorem upper_pair_mass {r : ℝ} (hr : r≤7/4) : ((1-(1/500:ℝ))/2)^(-r-2)≤14 := by
  have exactBound : (1000/499:ℝ)^(15/4:ℝ)≤14 :=
    rpow_le_of_pow_le (x := 1000/499) (X := 14) (by norm_num) (by norm_num) 15 4 (by norm_num) (by norm_num)
  rw [show ((1-(1/500:ℝ))/2)=1/(1000/499) by norm_num,show -r-2=-(r+2) by ring,
    inverse_power (by norm_num : (0:ℝ)≤1000/499)]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤1000/499) (by linarith only [hr])).trans exactBound

private theorem upper_pair_value {r : ℝ} (hr : r≤7/4) : (3/4:ℝ)^(-(r+1))≤9/4 := by
  have exactBound : (4/3:ℝ)^(11/4:ℝ)≤9/4 :=
    rpow_le_of_pow_le (x := 4/3) (X := 9/4) (by norm_num) (by norm_num) 11 4 (by norm_num) (by norm_num)
  rw [show (3/4:ℝ)=1/(4/3) by norm_num,inverse_power (by norm_num : (0:ℝ)≤4/3)]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4/3) (by linarith only [hr])).trans exactBound

private theorem lower_contrast {r : ℝ} (hr : r≤7/4) : (4/5:ℝ)≤(3/4:ℝ)^(r-1) := by
  have e : (4/5:ℝ)≤(3/4:ℝ)^(3/4:ℝ) :=
    le_rpow_of_pow_le (x := 3/4) (X := 4/5) (by norm_num) 3 4 (by norm_num) (by norm_num)
  exact e.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith only [hr]))

theorem near_equal_from_485 {p δ : ℝ} (hp : p∈Icc (27/10:ℝ) (11/4)) (hd : 0≤δ) (hu : δ≤3/200)
    (a z : Fin 3→ℝ) (mass : ∑ i,a i=1) (weights : ∀ i,(6/53:ℝ)≤a i)
    (rays : ∀ i,z i∈Icc (3/4:ℝ) 1) : TiltMoment p (1/8) (1/2-δ) a z := by
  let r := p-1
  have hLow : (17/10:ℝ)≤r := by dsimp only [r]; linarith only [hp.1]
  have hUp : r≤7/4 := by dsimp only [r]; linarith only [hp.2]
  have hr : 1<r := by linarith only [hLow]
  have hShift : 4*(1/8:ℝ)*δ*((1/3-6/53)/(1-6/53))≤1/500 := by
    have h := mul_le_mul_of_nonneg_left hu
      (by norm_num : (0:ℝ)≤4*(1/8)*((1/3-6/53)/(1-6/53)))
    nlinarith only [h]
  have invContrast : (3/4:ℝ)^(1-r)≤5/4 := by
    rw [show 1-r=-(r-1) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤3/4)]
    have e := inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3/4) (r-1)) (by norm_num : (0:ℝ)<4/5)
    exact (e.2 (lower_contrast hUp)).trans (by norm_num)
  have gain := mul_le_mul_of_nonneg_left (lower_contrast hUp) (by norm_num : (0:ℝ)≤((6/53)/(1-6/53))/2)
  have loss : r*δ*(3/4:ℝ)^(1-r)*(1+(1/8:ℝ)/12)≤(7/4)*(3/200)*(5/4)*(1+(1/8:ℝ)/12) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hUp hu hd (by norm_num)) invContrast
        (Real.rpow_nonneg (by norm_num) _) (by norm_num)) (by norm_num)
  have alpha : (17239/962560:ℝ)≤((6/53)/(1-6/53))/2*(3/4:ℝ)^(r-1)-
      r*δ*(3/4:ℝ)^(1-r)*(1+(1/8:ℝ)/12) := by nlinarith only [gain,loss]
  have beta : 4*(1/8:ℝ)*Real.sqrt (7/8)≤15/32 := by
    have h : Real.sqrt (7/8:ℝ)≤15/16 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith only [h]
  have C : 2*(2:ℝ)^r*(2249/675)≤23/2+1299/100-4*(1/8:ℝ)^2*14*(9/4)*1 := by
    have h := mul_le_mul_of_nonneg_right (upper_two hUp) (by norm_num : (0:ℝ)≤2*(2249/675))
    nlinarith only [h]
  have quad (x : ℝ) : 0≤(17239/962560:ℝ)*x^2-(15/32)*δ*x+(2249/675)*δ^2 :=
    quadratic_nonneg_of_determinant (by norm_num) (by norm_num)
  have h := near_equal_moment (η := 6/53) (L := 3/4) (γ := 1/8) (κ := 1/500) (S := 7/8)
    (G := 1) (X₀ := 23/2) (Y₀ := 1299/100) (K := 14) (V₀ := 9/4)
    (α := 17239/962560) (β := 15/32) (C := 2249/675)
    hr (by norm_num) (by norm_num) (by norm_num) hd (by linarith only [hu]) (by norm_num) (by norm_num)
    hShift a z weights mass rays (by norm_num [HlawkaDualHalfTiltedCovariance.slope])
    (by norm_num [HlawkaDualHalfTiltedCovariance.slope]) (by norm_num [coefficientSquare])
    (lower_light hLow hd hu) (lower_heavy hLow) (by norm_num) (by norm_num) (upper_pair_mass hUp)
    (upper_pair_value hUp) alpha beta C (fun x _ _ ↦ quad x)
  simpa only [r,sub_add_cancel] using h


end HlawkaDualHalfTiltedMinSixNearEqual

end

section

open Set HlawkaDualHalfFar HlawkaDualHalfTiltedTensor HlawkaDualHalfTiltedUnit
open HlawkaDualHalfTiltedMinSixNearEqual HlawkaDualHalfTiltedRational HlawkaDualHalfTiltedLink
open scoped BigOperators

namespace HlawkaDualHalfTiltedMinSixCoverage

set_option autoImplicit false

private theorem mass_bounds (face : Fin 3) (u : Fin 4→ℝ) (hs : u 1∈Icc 0 1) :
    (∀ j,masses face (6/53:ℝ) u j∈Icc (6/53) (4/5)) ∧ ∑ j,masses face (6/53:ℝ) u j=1 := by
  constructor
  · intro j
    fin_cases face <;> fin_cases j <;> constructor <;> simp [masses] <;> linarith only [hs.1,hs.2]
  · fin_cases face <;> simp [masses,Fin.sum_univ_three] <;> ring

theorem coveredNearEqual {p₀ p₁ : ℝ} {face : Fin 3} {lo hi : Fin 4→ℝ}
    (hp₀ : 27/10≤p₀) (hp₁ : p₁≤11/4)
    (hlo : ∀ i,(![97/200,0,3/4,0] : Fin 4→ℝ) i≤lo i)
    (hhi : ∀ i,hi i≤(![1/2,1,1,1] : Fin 4→ℝ) i) :
    TiltCoveredRange p₀ p₁ face ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) lo hi := by
  rw [show ((6/53:ℚ):ℝ)=(6/53:ℝ) by norm_num, show ((1/8:ℚ):ℝ)=(1/8:ℝ) by norm_num]
  intro p hp u hu
  have bounds (i : Fin 4) : (![97/200,0,3/4,0] : Fin 4→ℝ) i≤u i ∧ u i≤(![1/2,1,1,1] : Fin 4→ℝ) i :=
    ⟨(hlo i).trans (hu i).1,(hu i).2.trans (hhi i)⟩
  have hw : u 0∈Icc (97/200:ℝ) (1/2) := bounds 0
  have hs : u 1∈Icc (0:ℝ) 1 := bounds 1
  have hx : u 2∈Icc (3/4:ℝ) 1 := bounds 2
  have ht : u 3∈Icc (0:ℝ) 1 := bounds 3
  obtain ⟨weights, mass⟩ := mass_bounds face u hs
  have rays (i : Fin 3) : ray u i∈Icc (3/4:ℝ) 1 := by
    fin_cases i
    · exact hx
    · change u 2+(1-u 2)*u 3∈Icc (3/4:ℝ) 1
      exact ⟨hx.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx.2) ht.1)), by
        have h := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hx.2)
        linarith only [h]⟩
    · change (1:ℝ)∈Icc (3/4:ℝ) 1
      exact ⟨by norm_num, le_rfl⟩
  let δ := 1/2-u 0
  have hδ : 0≤δ := sub_nonneg.mpr hw.2
  have huδ : δ≤3/200 := by dsimp only [δ]; linarith only [hw.1]
  have time : (1/2:ℝ)-δ=u 0 := by dsimp only [δ]; ring
  have moment := near_equal_from_485 ⟨hp₀.trans hp.1,hp.2.trans hp₁⟩ hδ huδ
    (masses face (6/53:ℝ) u) (ray u) mass (fun i ↦ (weights i).1) rays
  rw [time] at moment
  have coeff (i : Fin 3) : 0<lightCoeff (1/8:ℝ) (u 0) (masses face (6/53:ℝ) u i) :=
    lightCoeff_pos_of_le_four_fifths (by norm_num) (by norm_num) (by linarith only [hw.1]) hw.2
      (by linarith only [(weights i).1]) (weights i).2
  exact (tiltMoment_iff_gap (by linarith only [hw.1]) (by linarith only [hw.2])
    (fun i ↦ (by norm_num : (0:ℝ)<6/53).trans_le (weights i).1) coeff).1 moment


end HlawkaDualHalfTiltedMinSixCoverage

end
open HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfTiltedTensor HlawkaDualHalfTiltedRational

open scoped BigOperators

set_option Elab.async false

set_option maxHeartbeats 0

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart000Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(-1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![97/200,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(-1/2:ℚ),(1/2:ℚ)]=(![989/2000,1,-1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1,0]:Fin 4→ℝ) i) ((![989/2000,1,-1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p043).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart000Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart001Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1/2:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1/2:ℚ),(0:ℚ)]=(![97/200,0,-1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]=(![989/2000,1,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1/2,0]:Fin 4→ℝ) i) ((![989/2000,1,0,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p044).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart001Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart002Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]=(![97/200,0,-1,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]=(![989/2000,1,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1,1/2]:Fin 4→ℝ) i) ((![989/2000,1,0,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p071).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart002Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart003Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]=(![97/200,0,-1,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]=(![989/2000,1,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1,3/4]:Fin 4→ℝ) i) ((![989/2000,1,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p080).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart003Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart004Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]=(![97/200,0,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)]=(![989/2000,1,1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,0,0]:Fin 4→ℝ) i) ((![989/2000,1,1/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p045).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart004Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart005Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]=(![97/200,0,1/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![989/2000,1/2,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,1/4,0]:Fin 4→ℝ) i) ((![989/2000,1/2,1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p033).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart005Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart006Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/4:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/4:ℚ),(0:ℚ)]=(![97/200,1/2,1/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![989/2000,1,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,1/4,0]:Fin 4→ℝ) i) ((![989/2000,1,1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p076).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart006Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart007Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]=(![97/200,0,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)]=(![989/2000,1,1/2,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,0,1/2]:Fin 4→ℝ) i) ((![989/2000,1,1/2,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p061).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart007Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart008Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(3/4:ℚ)]=(![97/200,0,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]=(![989/2000,1,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,0,3/4]:Fin 4→ℝ) i) ((![989/2000,1,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p083).2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart008Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart009Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(5/8:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]=(![97/200,0,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(5/8:ℚ),(1/2:ℚ)]=(![989/2000,1,5/8,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,1/2,0]:Fin 4→ℝ) i) ((![989/2000,1,5/8,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p009).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart009Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart010Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]=(![97/200,0,5/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1/2:ℚ)]=(![989/2000,1/2,3/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,5/8,0]:Fin 4→ℝ) i) ((![989/2000,1/2,3/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p076).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart010Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart011Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(5/8:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(5/8:ℚ),(0:ℚ)]=(![97/200,1/2,5/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]=(![989/2000,1,3/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,5/8,0]:Fin 4→ℝ) i) ((![989/2000,1,3/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p073).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart011Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart012Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![97/200,0,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]=(![989/2000,1/2,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,1/2,1/2]:Fin 4→ℝ) i) ((![989/2000,1/2,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p002).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart012Split4

namespace HlawkaHalfTiltedMinSix2FirstPrunedPart013Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![97/200,1/2,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]=(![989/2000,1,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,1/2,1/2]:Fin 4→ℝ) i) ((![989/2000,1,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p060).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2FirstPrunedPart013Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart000Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![97/200,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)]=(![989/2000,1/4,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1,0]:Fin 4→ℝ) i) ((![989/2000,1/4,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p059).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart000Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart001Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ)]=(![97/200,1/4,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]=(![989/2000,1/2,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/4,-1,0]:Fin 4→ℝ) i) ((![989/2000,1/2,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p029).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart001Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart002Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(-1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(-1:ℚ),(0:ℚ)]=(![97/200,1/2,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(-1/2:ℚ),(1:ℚ)]=(![989/2000,1,-1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,-1,0]:Fin 4→ℝ) i) ((![989/2000,1,-1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p057).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart002Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart003Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(0:ℚ)]=(![97/200,1/2,-1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]=(![989/2000,1,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,-1/2,0]:Fin 4→ℝ) i) ((![989/2000,1,0,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p086).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart003Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart004Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(-1/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]=(![97/200,1/2,-1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(-1/4:ℚ),(1:ℚ)]=(![989/2000,1,-1/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,-1/2,1/2]:Fin 4→ℝ) i) ((![989/2000,1,-1/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p041).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart004Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart005Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(-1/4:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(-1/4:ℚ),(1/2:ℚ)]=(![97/200,1/2,-1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)]=(![989/2000,3/4,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,-1/4,1/2]:Fin 4→ℝ) i) ((![989/2000,3/4,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p078).2.2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart005Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart006Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(3/4:ℚ),(-1/4:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(3/4:ℚ),(-1/4:ℚ),(1/2:ℚ)]=(![97/200,3/4,-1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]=(![989/2000,1,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,3/4,-1/4,1/2]:Fin 4→ℝ) i) ((![989/2000,1,0,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p086).2.2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart006Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart007Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]=(![97/200,3/4,-1/4,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)]=(![989/2000,7/8,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,3/4,-1/4,3/4]:Fin 4→ℝ) i) ((![989/2000,7/8,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p085).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart007Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart008Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(7/8:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(7/8:ℚ),(-1/4:ℚ),(3/4:ℚ)]=(![97/200,7/8,-1/4,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]=(![989/2000,1,-1/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,7/8,-1/4,3/4]:Fin 4→ℝ) i) ((![989/2000,1,-1/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p040).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart008Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart009Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(7/8:ℚ),(-1/8:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(7/8:ℚ),(-1/8:ℚ),(3/4:ℚ)]=(![97/200,7/8,-1/8,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]=(![989/2000,1,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,7/8,-1/8,3/4]:Fin 4→ℝ) i) ((![989/2000,1,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p070).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart009Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart010Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1/4:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]=(![97/200,0,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/4:ℚ),(1/2:ℚ),(1:ℚ)]=(![989/2000,1/4,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,0,0]:Fin 4→ℝ) i) ((![989/2000,1/4,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p025).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart010Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart011Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ)]=(![97/200,1/4,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]=(![989/2000,1/2,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/4,0,0]:Fin 4→ℝ) i) ((![989/2000,1/2,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p028).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart011Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart012Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ)]=(![97/200,1/2,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/4:ℚ),(1:ℚ)]=(![989/2000,1,1/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,0,0]:Fin 4→ℝ) i) ((![989/2000,1,1/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p026).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart012Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart013Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/4:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/4:ℚ),(0:ℚ)]=(![97/200,1/2,1/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]=(![989/2000,1,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,1/4,0]:Fin 4→ℝ) i) ((![989/2000,1,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p005).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart013Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart014Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1/4:ℚ),(5/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]=(![97/200,0,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/4:ℚ),(5/8:ℚ),(1:ℚ)]=(![989/2000,1/4,5/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,1/2,0]:Fin 4→ℝ) i) ((![989/2000,1/4,5/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p001).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart014Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart015Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1/4:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]=(![97/200,0,5/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/4:ℚ),(3/4:ℚ),(1:ℚ)]=(![989/2000,1/4,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,5/8,0]:Fin 4→ℝ) i) ((![989/2000,1/4,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p039).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart015Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart016Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/4:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/4:ℚ),(1/2:ℚ),(0:ℚ)]=(![97/200,1/4,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]=(![989/2000,1/2,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/4,1/2,0]:Fin 4→ℝ) i) ((![989/2000,1/2,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p022).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart016Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart017Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(5/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(0:ℚ)]=(![97/200,1/2,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(5/8:ℚ),(1:ℚ)]=(![989/2000,1,5/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,1/2,0]:Fin 4→ℝ) i) ((![989/2000,1,5/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p069).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart017Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart018Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(5/8:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(11/16:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(5/8:ℚ),(0:ℚ)]=(![97/200,1/2,5/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(11/16:ℚ),(1:ℚ)]=(![989/2000,1,11/16,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,5/8,0]:Fin 4→ℝ) i) ((![989/2000,1,11/16,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p080).2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart018Split4

namespace HlawkaHalfTiltedMinSix2SecondPrunedPart019Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(11/16:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(11/16:ℚ),(0:ℚ)]=(![97/200,1/2,11/16,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]=(![989/2000,1,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,11/16,0]:Fin 4→ℝ) i) ((![989/2000,1,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p032).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2SecondPrunedPart019Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart000Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(-1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![97/200,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(-1/2:ℚ),(1/2:ℚ)]=(![989/2000,1,-1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1,0]:Fin 4→ℝ) i) ((![989/2000,1,-1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p068).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart000Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart001Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1/2:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1/2:ℚ),(0:ℚ)]=(![97/200,0,-1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]=(![989/2000,1,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1/2,0]:Fin 4→ℝ) i) ((![989/2000,1,0,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p031).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart001Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart002Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(0:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]=(![97/200,0,-1,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(0:ℚ),(3/4:ℚ)]=(![989/2000,1/2,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1,1/2]:Fin 4→ℝ) i) ((![989/2000,1/2,0,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p030).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart002Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart003Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(-1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]=(![97/200,0,-1,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(-1/2:ℚ),(1:ℚ)]=(![989/2000,1/2,-1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1,3/4]:Fin 4→ℝ) i) ((![989/2000,1/2,-1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p081).2.2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart003Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart004Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1/2:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1/2:ℚ),(3/4:ℚ)]=(![97/200,0,-1/2,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]=(![989/2000,1/2,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1/2,3/4]:Fin 4→ℝ) i) ((![989/2000,1/2,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p077).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart004Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart005Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(-1:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(-1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(-1:ℚ),(1/2:ℚ)]=(![97/200,1/2,-1,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(-1/2:ℚ),(1:ℚ)]=(![989/2000,1,-1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,-1,1/2]:Fin 4→ℝ) i) ((![989/2000,1,-1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p074).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart005Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart006Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]=(![97/200,1/2,-1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]=(![989/2000,1,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,-1/2,1/2]:Fin 4→ℝ) i) ((![989/2000,1,0,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p079).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart006Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart007Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(-1/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(3/4:ℚ)]=(![97/200,1/2,-1/2,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(-1/4:ℚ),(1:ℚ)]=(![989/2000,1,-1/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,-1/2,3/4]:Fin 4→ℝ) i) ((![989/2000,1,-1/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p021).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart007Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart008Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(-1/4:ℚ),(3/4:ℚ)]=(![97/200,1/2,-1/4,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)]=(![989/2000,3/4,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,-1/4,3/4]:Fin 4→ℝ) i) ((![989/2000,3/4,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p085).2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart008Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart009Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]=(![97/200,3/4,-1/4,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]=(![989/2000,1,-1/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,3/4,-1/4,3/4]:Fin 4→ℝ) i) ((![989/2000,1,-1/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p036).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart009Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart010Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(3/4:ℚ),(-1/8:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(3/4:ℚ),(-1/8:ℚ),(3/4:ℚ)]=(![97/200,3/4,-1/8,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]=(![989/2000,1,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,3/4,-1/8,3/4]:Fin 4→ℝ) i) ((![989/2000,1,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p027).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart010Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart011Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]=(![97/200,0,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)]=(![989/2000,1,1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,0,0]:Fin 4→ℝ) i) ((![989/2000,1,1/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p080).2.2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart011Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart012Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]=(![97/200,0,1/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![989/2000,1,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,1/4,0]:Fin 4→ℝ) i) ((![989/2000,1,1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p046).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart012Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart013Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]=(![97/200,0,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(3/4:ℚ)]=(![989/2000,1/2,1/2,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,0,1/2]:Fin 4→ℝ) i) ((![989/2000,1/2,1/2,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p020).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart013Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart014Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(0:ℚ),(3/4:ℚ)]=(![97/200,0,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]=(![989/2000,1/2,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,0,3/4]:Fin 4→ℝ) i) ((![989/2000,1/2,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p077).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart014Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart015Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)]=(![97/200,1/2,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/4:ℚ),(1:ℚ)]=(![989/2000,1,1/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,0,1/2]:Fin 4→ℝ) i) ((![989/2000,1,1/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p067).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart015Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart016Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)]=(![97/200,1/2,1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]=(![989/2000,1,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,1/4,1/2]:Fin 4→ℝ) i) ((![989/2000,1,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p015).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart016Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart017Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(5/8:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]=(![97/200,0,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(5/8:ℚ),(1/2:ℚ)]=(![989/2000,1,5/8,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,1/2,0]:Fin 4→ℝ) i) ((![989/2000,1,5/8,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p078).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart017Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart018Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]=(![97/200,0,5/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]=(![989/2000,1,3/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,5/8,0]:Fin 4→ℝ) i) ((![989/2000,1,3/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p037).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart018Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart019Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![97/200,0,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(3/4:ℚ)]=(![989/2000,1/2,3/4,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,1/2,1/2]:Fin 4→ℝ) i) ((![989/2000,1/2,3/4,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p019).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart019Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart020Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(3/4:ℚ)]) (realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(3/4:ℚ)]=(![97/200,0,1/2,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]=(![989/2000,1/2,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,1/2,3/4]:Fin 4→ℝ) i) ((![989/2000,1/2,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p078).2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart020Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart021Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(5/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![97/200,1/2,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(5/8:ℚ),(1:ℚ)]=(![989/2000,1,5/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,1/2,1/2]:Fin 4→ℝ) i) ((![989/2000,1,5/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p074).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart021Split4

namespace HlawkaHalfTiltedMinSix2ThirdPrunedPart022Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(1/2:ℚ),(5/8:ℚ),(1/2:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(97/200:ℚ),(1/2:ℚ),(5/8:ℚ),(1/2:ℚ)]=(![97/200,1/2,5/8,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]=(![989/2000,1,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,1/2,5/8,1/2]:Fin 4→ℝ) i) ((![989/2000,1,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p038).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix2ThirdPrunedPart022Split4

section
open HlawkaDualHalfFarRational HlawkaDualHalfTiltedRational

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace HlawkaHalfTiltedMinSix2FirstPrunedSplit4

theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) :=
  (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (0:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) 2 (-1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2FirstPrunedPart000Split4.certified HlawkaHalfTiltedMinSix2FirstPrunedPart001Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2FirstPrunedPart002Split4.certified HlawkaHalfTiltedMinSix2FirstPrunedPart003Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) 2 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2FirstPrunedPart004Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2FirstPrunedPart005Split4.certified HlawkaHalfTiltedMinSix2FirstPrunedPart006Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2FirstPrunedPart007Split4.certified HlawkaHalfTiltedMinSix2FirstPrunedPart008Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) 2 (5/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2FirstPrunedPart009Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2FirstPrunedPart010Split4.certified HlawkaHalfTiltedMinSix2FirstPrunedPart011Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2FirstPrunedPart012Split4.certified HlawkaHalfTiltedMinSix2FirstPrunedPart013Split4.certified)) (HlawkaDualHalfTiltedMinSixCoverage.coveredNearEqual (face := 0) (p₀ := (⟨27,10⟩ : EndpointExponent).real) (p₁ := (⟨11,4⟩ : EndpointExponent).real) (lo := realVector ![(97/200:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (hi := realVector ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) (by norm_num [EndpointExponent.real]) (by norm_num [EndpointExponent.real]) (by intro i; fin_cases i <;> norm_num [realVector]) (by intro i; fin_cases i <;> norm_num [realVector])))))


end HlawkaHalfTiltedMinSix2FirstPrunedSplit4
end


section
open HlawkaDualHalfFarRational HlawkaDualHalfTiltedRational

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace HlawkaHalfTiltedMinSix2SecondPrunedSplit4

theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) :=
  (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (0:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) 1 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart000Split4.certified HlawkaHalfTiltedMinSix2SecondPrunedPart001Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart002Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart003Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart004Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(-1/4:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 1 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart005Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(3/4:ℚ),(-1/4:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart006Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 1 (7/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart007Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(7/8:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart008Split4.certified HlawkaHalfTiltedMinSix2SecondPrunedPart009Split4.certified)))))))) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]) 1 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart010Split4.certified HlawkaHalfTiltedMinSix2SecondPrunedPart011Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 2 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart012Split4.certified HlawkaHalfTiltedMinSix2SecondPrunedPart013Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]) 1 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1/4:ℚ),(3/4:ℚ),(1:ℚ)]) 2 (5/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart014Split4.certified HlawkaHalfTiltedMinSix2SecondPrunedPart015Split4.certified) HlawkaHalfTiltedMinSix2SecondPrunedPart016Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 2 (5/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart017Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(5/8:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 2 (11/16:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2SecondPrunedPart018Split4.certified HlawkaHalfTiltedMinSix2SecondPrunedPart019Split4.certified))) (HlawkaDualHalfTiltedMinSixCoverage.coveredNearEqual (face := 1) (p₀ := (⟨27,10⟩ : EndpointExponent).real) (p₁ := (⟨11,4⟩ : EndpointExponent).real) (lo := realVector ![(97/200:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (hi := realVector ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) (by norm_num [EndpointExponent.real]) (by norm_num [EndpointExponent.real]) (by intro i; fin_cases i <;> norm_num [realVector]) (by intro i; fin_cases i <;> norm_num [realVector])))))


end HlawkaHalfTiltedMinSix2SecondPrunedSplit4
end


section
open HlawkaDualHalfFarRational HlawkaDualHalfTiltedRational

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace HlawkaHalfTiltedMinSix2ThirdPrunedSplit4

theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((1/8:ℚ):ℝ) (realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) :=
  (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (0:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) 2 (-1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart000Split4.certified HlawkaHalfTiltedMinSix2ThirdPrunedPart001Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart002Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]) (hi := ![(989/2000:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart003Split4.certified HlawkaHalfTiltedMinSix2ThirdPrunedPart004Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(-1:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart005Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart006Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(-1/2:ℚ),(3/4:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart007Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 1 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart008Split4.certified (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart009Split4.certified HlawkaHalfTiltedMinSix2ThirdPrunedPart010Split4.certified))))))) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) 2 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart011Split4.certified HlawkaHalfTiltedMinSix2ThirdPrunedPart012Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart013Split4.certified HlawkaHalfTiltedMinSix2ThirdPrunedPart014Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 2 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart015Split4.certified HlawkaHalfTiltedMinSix2ThirdPrunedPart016Split4.certified))) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) 2 (5/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart017Split4.certified HlawkaHalfTiltedMinSix2ThirdPrunedPart018Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart019Split4.certified HlawkaHalfTiltedMinSix2ThirdPrunedPart020Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]) (hi := ![(989/2000:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 2 (5/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix2ThirdPrunedPart021Split4.certified HlawkaHalfTiltedMinSix2ThirdPrunedPart022Split4.certified))) (HlawkaDualHalfTiltedMinSixCoverage.coveredNearEqual (face := 2) (p₀ := (⟨27,10⟩ : EndpointExponent).real) (p₁ := (⟨11,4⟩ : EndpointExponent).real) (lo := realVector ![(97/200:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (hi := realVector ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) (by norm_num [EndpointExponent.real]) (by norm_num [EndpointExponent.real]) (by intro i; fin_cases i <;> norm_num [realVector]) (by intro i; fin_cases i <;> norm_num [realVector])))))


end HlawkaHalfTiltedMinSix2ThirdPrunedSplit4
end


private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num

private theorem hGamma : ((1/8:ℚ):ℝ)=(1/8:ℝ) := by norm_num

private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]

private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]

theorem solution :
    ∀ face : Fin 3,
      ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![97/200,0,-1,0]:Fin 4→ℝ) i) ((![989/2000,1,1,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 1/8
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (face:Fin 3)=0 then ![e,l,r] else if (face:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := by

  have loCast : realVector ![(97/200:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![97/200,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]

  have hiCast : realVector ![(989/2000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]=(![989/2000,1,1,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]

  intro face
  fin_cases face
  · have hFace : (⟨0,by decide⟩:Fin 3)=(0:Fin 3) := by decide
    simpa only [hFace,TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using HlawkaHalfTiltedMinSix2FirstPrunedSplit4.certified
  · have hFace : (⟨1,by decide⟩:Fin 3)=(1:Fin 3) := by decide
    simpa only [hFace,TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using HlawkaHalfTiltedMinSix2SecondPrunedSplit4.certified
  · have hFace : (⟨2,by decide⟩:Fin 3)=(2:Fin 3) := by decide
    simpa only [hFace,TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using HlawkaHalfTiltedMinSix2ThirdPrunedSplit4.certified

#print axioms solution
