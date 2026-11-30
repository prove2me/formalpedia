-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_full
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T03:21:19.871342+00:00
-- url     : https://prove2.me/submissions/a078c593-8771-4cf6-bf83-3ade5549db9c

import Theorems.hex_f0.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p022
import Theorems.hex_26.hex_83.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p019
import Theorems.hex_00.hex_26.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p024
import Theorems.hex_86.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p017
import Theorems.hex_aa.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p023
import Theorems.hex_26.hex_c8.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p025
import Theorems.hex_71.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p015
import Theorems.hex_05.hex_83.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p021
import Theorems.hex_c6.hex_02.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p004
import Theorems.hex_53.hex_4a.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p003
import Theorems.hex_cd.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p016
import Theorems.hex_78.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p020
import Theorems.hex_aa.hex_fe.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p000
import Theorems.hex_1c.hex_31.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p008
import Theorems.hex_55.hex_b3.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p013
import Theorems.hex_b2.hex_fd.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p029
import Theorems.hex_55.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p012
import Theorems.hex_86.hex_ea.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p007
import Theorems.hex_87.hex_32.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p018
import Theorems.hex_e1.hex_91.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p001
import Theorems.hex_5b.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p026
import Theorems.hex_ba.hex_3c.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p028
import Theorems.hex_b2.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p009
import Theorems.hex_c8.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p006
import Theorems.hex_67.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p010
import Theorems.hex_84.hex_db.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p011
import Theorems.hex_25.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p027
import Theorems.hex_65.hex_6e.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p005
import Theorems.hex_dd.hex_dd.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p002
import Theorems.hex_0a.hex_58.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_relative_p014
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
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue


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

open HlawkaDualHalfFar
open scoped BigOperators

namespace HlawkaDualHalfFarRational

def realVector {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (v i : ℝ)

@[simp] theorem cast_corner (lo hi : Fin 4 → ℚ) (k : Corner) :
    realVector (cornerCoordinate lo hi k)=cornerCoordinate (realVector lo) (realVector hi) k := by
  funext i
  rcases k with ⟨a,b,c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> rfl

@[simp] theorem cast_pos_mass (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((cubePositiveMass e u i : ℚ) : ℝ)=cubePositiveMass (e:ℝ) (realVector u) i := by
  fin_cases i <;> simp [cubePositiveMass,positiveProfile,lightMass,realVector]

@[simp] theorem cast_pos_value (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((cubePositiveValue e u i : ℚ) : ℝ)=cubePositiveValue (e:ℝ) (realVector u) i := by
  fin_cases i <;> simp [cubePositiveValue,positiveProfile,lightValue,lightMass,ray,realVector,Fin.sum_univ_three]

@[simp] theorem cast_pair_mass (e : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((cubePairMass e u j : ℚ) : ℝ)=cubePairMass (e:ℝ) (realVector u) j := by
  fin_cases j <;> simp [cubePairMass,pairedProfile,lightMass,realVector]

@[simp] theorem cast_pair_value (e : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((cubePairValue e u j : ℚ) : ℝ)=cubePairValue (e:ℝ) (realVector u) j := by
  fin_cases j <;> simp [cubePairValue,pairedProfile,lightValue,lightMass,ray,realVector]

@[simp] theorem cast_relative_coeff (c : ℚ) (i : Fin 4) :
    ((relativeCoeff c i : ℚ) : ℝ)=relativeCoeff (c:ℝ) i := by
  fin_cases i <;> simp [relativeCoeff]

@[simp] theorem cast_anchor (e : ℚ) (lo hi : Fin 4 → ℚ) (i : Fin 4) :
    ((cubeAnchor e lo hi i : ℚ) : ℝ)=cubeAnchor (e:ℝ) (realVector lo) (realVector hi) i := by
  unfold cubeAnchor
  simp only [Rat.cast_div,cast_pos_mass,cast_pos_value]
  have eq : realVector (mixedCoordinate lo hi (fun _ ↦ 1/2)) =
      mixedCoordinate (realVector lo) (realVector hi) (fun _ ↦ 1/2) := by
    funext k
    simp [realVector,mixedCoordinate]
  rw [eq]

def RationalCube (e : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  (∀ k i, 0<cubePositiveMass e (cornerCoordinate lo hi k) i ∧
    |cubePositiveValue e (cornerCoordinate lo hi k) i|≤cubePositiveMass e (cornerCoordinate lo hi k) i) ∧
  (∀ k j, 0<cubePairMass e (cornerCoordinate lo hi k) j ∧
    |cubePairValue e (cornerCoordinate lo hi k) j|≤cubePairMass e (cornerCoordinate lo hi k) j)

theorem normalized_of_rational {e : ℚ} {lo hi : Fin 4 → ℚ}
    (h : RationalCube e lo hi) : NormalizedCube (e:ℝ) (realVector lo) (realVector hi) := by
  constructor
  · intro k i
    have a : (0:ℝ)<((cubePositiveMass e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).1
    have b : |((cubePositiveValue e (cornerCoordinate lo hi k) i:ℚ):ℝ)|≤
        ((cubePositiveMass e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).2
    simpa only [cast_pos_mass,cast_pos_value,cast_corner] using And.intro a b
  · intro k j
    have a : (0:ℝ)<((cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).1
    have b : |((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ)|≤
        ((cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).2
    simpa only [cast_pair_mass,cast_pair_value,cast_corner] using And.intro a b

def RationalPairRange (e : ℚ) (lo hi : Fin 4 → ℚ) (pl pu : Fin 3 → ℚ) : Prop :=
  ∀ k j, pl j*cubePairMass e (cornerCoordinate lo hi k) j≤cubePairValue e (cornerCoordinate lo hi k) j ∧
    cubePairValue e (cornerCoordinate lo hi k) j≤pu j*cubePairMass e (cornerCoordinate lo hi k) j

theorem pair_range_of_rational {e : ℚ} {lo hi : Fin 4 → ℚ} {pl pu : Fin 3 → ℚ}
    (h : RationalPairRange e lo hi pl pu) (k : Corner) (j : Fin 3) :
    realVector pl j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j ∧
    cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      realVector pu j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j := by
  have a : ((pl j*cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).1
  have b : ((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((pu j*cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).2
  simpa only [Rat.cast_mul,cast_pair_mass,cast_pair_value,cast_corner,realVector] using And.intro a b

def RationalVertexGap (e c g : ℚ) (lo hi a b : Fin 4 → ℚ) (d f : Fin 3 → ℚ) : Prop :=
  ∀ k, g ≤ (∑ i, relativeCoeff c i*(a i*cubePositiveMass e (cornerCoordinate lo hi k) i+
    b i*cubePositiveValue e (cornerCoordinate lo hi k) i))-
    ∑ j, (d j*cubePairMass e (cornerCoordinate lo hi k) j+f j*cubePairValue e (cornerCoordinate lo hi k) j)

theorem vertex_gap_of_rational {e c g : ℚ} {lo hi a b : Fin 4 → ℚ} {d f : Fin 3 → ℚ}
    (h : RationalVertexGap e c g lo hi a b d f) (k : Corner) :
    (g:ℝ) ≤ (∑ i, relativeCoeff (c:ℝ) i*(realVector a i*
        cubePositiveMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i+
      realVector b i*cubePositiveValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i))-
    ∑ j, (realVector d j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j+
      realVector f j*cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j) := by
  have bound : (g:ℝ) ≤ ((∑ i, relativeCoeff c i*(a i*cubePositiveMass e (cornerCoordinate lo hi k) i+
      b i*cubePositiveValue e (cornerCoordinate lo hi k) i))-
      ∑ j, (d j*cubePairMass e (cornerCoordinate lo hi k) j+f j*cubePairValue e (cornerCoordinate lo hi k) j) : ℚ) := by
    exact_mod_cast h k
  simpa only [Rat.cast_sub,Rat.cast_sum,Rat.cast_add,Rat.cast_mul,cast_relative_coeff,
    cast_pos_mass,cast_pos_value,cast_pair_mass,cast_pair_value,cast_corner,realVector] using bound


structure PowerBounds where
  lower : ℚ
  upper : ℚ

def PowerBounds.valid (b : PowerBounds) (x : ℚ) (n d : ℕ) : Prop :=
  0≤x ∧ 0≤b.lower ∧ 0≤b.upper ∧ b.lower^d≤x^n ∧ x^n≤b.upper^d

theorem PowerBounds.sound {b : PowerBounds} {x : ℚ} {n d : ℕ} (hd : 0<d)
    (h : b.valid x n d) : (b.lower:ℝ)≤(x:ℝ)^((n:ℝ)/d) ∧ (x:ℝ)^((n:ℝ)/d)≤(b.upper:ℝ) := by
  exact power_enclosure (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2.1)
    hd (by exact_mod_cast h.2.2.2.1) (by exact_mod_cast h.2.2.2.2)

private theorem absolute_affine_bound {a b l u x r : ℝ} (h : l≤x ∧ x≤u)
    (hl : |b-a*l|≤r) (hu : |b-a*u|≤r) : |b-a*x|≤r := by
  rw [abs_le] at hl hu ⊢
  rcases le_total 0 a with ha | ha
  · have hL := mul_le_mul_of_nonneg_left h.1 ha
    have hU := mul_le_mul_of_nonneg_left h.2 ha
    exact ⟨by linarith [hu.1],by linarith [hl.2]⟩
  · have hL := mul_le_mul_of_nonpos_left h.1 ha
    have hU := mul_le_mul_of_nonpos_left h.2 ha
    exact ⟨by linarith [hl.1],by linarith [hu.2]⟩

def signedSlope (q x : ℚ) : ℚ := if 0≤x then q else -q

private theorem signedSlope_cast {q x : ℚ} {p : ℝ} (hp : (q:ℝ)=p) :
    p*HlawkaTwoPlusTwo.signedPower (p-1) (x:ℝ) = (signedSlope q x:ℝ)*|(x:ℝ)|^(p-1) := by
  by_cases hx : 0≤x
  · have hx' : 0≤(x:ℝ) := by exact_mod_cast hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx',abs_of_nonneg hx',hp]
  · have hx' : (x:ℝ)<0 := by exact_mod_cast lt_of_not_ge hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx'.not_ge,abs_of_neg hx',hp]

structure EndpointData where
  offset : Fin 4 → ℚ
  slope : Fin 4 → ℚ
  radius : Fin 4 → ℚ
  pairOffset : Fin 3 → ℚ
  pairSlope : Fin 3 → ℚ
  pairLower : Fin 3 → ℚ
  pairUpper : Fin 3 → ℚ
  anchorPowers : Fin 4 → PowerBounds
  anchorSlopes : Fin 4 → PowerBounds
  lowerPowers : Fin 3 → PowerBounds
  upperPowers : Fin 3 → PowerBounds

def EndpointData.valid (d : EndpointData) (n den : ℕ) (e c g : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  let q : ℚ := (n:ℚ)/den
  (∀ i,
    let x := cubeAnchor e lo hi i
    let a := signedSlope q x
    (d.anchorPowers i).valid |x| n den ∧ (d.anchorSlopes i).valid |x| (n-den) den ∧
    d.offset i+d.radius i≤(1-q)*(d.anchorPowers i).upper ∧
    |d.slope i-a*(d.anchorSlopes i).lower|≤d.radius i ∧
    |d.slope i-a*(d.anchorSlopes i).upper|≤d.radius i) ∧
  (∀ j,
    (d.lowerPowers j).valid |d.pairLower j| n den ∧ (d.upperPowers j).valid |d.pairUpper j| n den ∧
    (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j ∧
    (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j) ∧
  RationalPairRange e lo hi d.pairLower d.pairUpper ∧
  RationalVertexGap e c g lo hi d.offset d.slope d.pairOffset d.pairSlope

noncomputable def EndpointData.sound {d : EndpointData} {n den : ℕ} {e c g : ℚ} {lo hi : Fin 4 → ℚ}
    (hden : 0<den) (hn : den≤n) (h : d.valid n den e c g lo hi) :
    EndpointSupport (e:ℝ) (c:ℝ) ((n:ℝ)/den) (g:ℝ) (realVector lo) (realVector hi) := by
  let q : ℚ := (n:ℚ)/den
  let p : ℝ := (n:ℝ)/den
  have hden' : (0:ℝ)<den := by exact_mod_cast hden
  have hp : 1≤p := (le_div_iff₀ hden').2 (by simpa only [one_mul] using (show (den:ℝ)≤n by exact_mod_cast hn))
  have hq : (q:ℝ)=p := by simp [q,p]
  have exponent : ((↑(n-den) : ℝ)/den)=p-1 := by
    rw [Nat.cast_sub hn]
    dsimp [p]
    field_simp [hden'.ne']
  refine {
    offset := realVector d.offset, slope := realVector d.slope, radius := realVector d.radius,
    pairOffset := realVector d.pairOffset, pairSlope := realVector d.pairSlope,
    pairLower := realVector d.pairLower, pairUpper := realVector d.pairUpper,
    offset_le := ?_, slope_le := ?_, pair_lower := ?_, pair_upper := ?_,
    pair_range := pair_range_of_rational h.2.2.1,
    vertex_gap := vertex_gap_of_rational h.2.2.2 }
  · intro i
    have fits := h.1 i
    have power := (PowerBounds.sound hden fits.1).2
    simp only [Rat.cast_abs,cast_anchor] at power
    have offset : ((d.offset i+d.radius i:ℚ):ℝ)≤(((1-q)*(d.anchorPowers i).upper:ℚ):ℝ) := by
      exact_mod_cast fits.2.2.1
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,hq] at offset
    exact offset.trans (mul_le_mul_of_nonpos_left power (sub_nonpos.mpr hp))
  · intro i
    have fits := h.1 i
    let a := signedSlope q (cubeAnchor e lo hi i)
    have power := PowerBounds.sound hden fits.2.1
    simp only [Rat.cast_abs,cast_anchor,exponent] at power
    have lower : |((d.slope i-a*(d.anchorSlopes i).lower:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.1
    have upper : |((d.slope i-a*(d.anchorSlopes i).upper:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.2
    simp only [Rat.cast_sub,Rat.cast_mul] at lower upper
    have form := signedSlope_cast (x := cubeAnchor e lo hi i) hq
    rw [cast_anchor] at form
    change |(d.slope i:ℝ)-p*HlawkaTwoPlusTwo.signedPower (p-1)
      (cubeAnchor (e:ℝ) (realVector lo) (realVector hi) i)|≤(d.radius i:ℝ)
    rw [form]
    exact absolute_affine_bound power lower upper
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j := fits.2.2.1
    exact power.trans (by change ((d.lowerPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairLower j:ℝ); exact_mod_cast cap)
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.2.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j := fits.2.2.2
    exact power.trans (by change ((d.upperPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairUpper j:ℝ); exact_mod_cast cap)


inductive CertificateTree where
  | cell (lower upper : EndpointData)
  | split (axis : Fin 4) (midpoint : ℚ) (lower upper : CertificateTree)

def CertificateTree.valid (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Prop
  | .cell eL eU => (∀ i, lo i<hi i) ∧ RationalCube e lo hi ∧
      eL.valid 27 10 e c (1/20000) lo hi ∧ eU.valid 11 4 e c (1/20000) lo hi
  | .split axis midpoint eL eU =>
      CertificateTree.valid e c lo (Function.update hi axis midpoint) eL ∧
      CertificateTree.valid e c (Function.update lo axis midpoint) hi eU

instance (e : ℚ) (lo hi : Fin 4 → ℚ) : Decidable (RationalCube e lo hi) := by
  unfold RationalCube
  infer_instance

instance (d : EndpointData) (n den : ℕ) (e c g : ℚ) (lo hi : Fin 4 → ℚ) :
    Decidable (d.valid n den e c g lo hi) := by
  unfold EndpointData.valid PowerBounds.valid RationalPairRange RationalVertexGap
  infer_instance

private def decideTree (e c : ℚ) (lo hi : Fin 4 → ℚ) (tree : CertificateTree) :
    Decidable (tree.valid e c lo hi) :=
  match tree with
  | .cell lower upper => by
      change Decidable ((∀ i, lo i<hi i) ∧ RationalCube e lo hi ∧
        lower.valid 27 10 e c (1/20000) lo hi ∧ upper.valid 11 4 e c (1/20000) lo hi)
      infer_instance
  | .split axis midpoint lower upper => by
      change Decidable (lower.valid e c lo (Function.update hi axis midpoint) ∧
        upper.valid e c (Function.update lo axis midpoint) hi)
      letI := decideTree e c lo (Function.update hi axis midpoint) lower
      letI := decideTree e c (Function.update lo axis midpoint) hi upper
      infer_instance
termination_by structural tree

instance (e c : ℚ) (lo hi : Fin 4 → ℚ) (tree : CertificateTree) : Decidable (tree.valid e c lo hi) :=
  decideTree e c lo hi tree

@[simp] theorem realVector_update {n : ℕ} (m : Fin n → ℚ) (axis : Fin n) (v : ℚ) :
    realVector (Function.update m axis v)=Function.update (realVector m) axis (v:ℝ) := by
  funext i
  by_cases h : i=axis
  · subst i; simp [realVector]
  · simp [realVector,Function.update_of_ne h]

theorem CertificateTree.sound {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Set.Icc 0 1) (h : tree.valid e c lo hi) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    rcases h with ⟨positive,norm,checkLow,checkHigh⟩
    have low := EndpointData.sound (by decide : 0<10) (by decide : 10≤27) checkLow
    have high := EndpointData.sound (by decide : 0<4) (by decide : 4≤11) checkHigh
    have error : (((1/20000:ℚ):ℝ))=(1/20000:ℝ) := by norm_num
    rw [error] at low high
    exact coveredBox_of_support hc (fun i ↦ Rat.cast_lt.mpr (positive i))
      (normalized_of_rational norm) low high
  | split axis midpoint lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := h
    apply coveredBox_split axis (midpoint := (midpoint:ℝ))
    · simpa only [realVector_update] using ihL hL
    · simpa only [realVector_update] using ihU hU


theorem covered_rational_split {e c midpoint : ℚ} {lo hi : Fin 4 → ℚ} (axis : Fin 4)
    (hL : CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector (Function.update hi axis midpoint)))
    (hU : CoveredBox (e:ℝ) (c:ℝ) (realVector (Function.update lo axis midpoint)) (realVector hi)) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  apply coveredBox_split axis (midpoint := (midpoint:ℝ))
  · simpa only [realVector_update] using hL
  · simpa only [realVector_update] using hU


def CertificateTree.check (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Bool
  | .cell lower upper =>
      decide (∀ i, lo i<hi i) && decide (RationalCube e lo hi) &&
        decide (lower.valid 27 10 e c (1/20000) lo hi) && decide (upper.valid 11 4 e c (1/20000) lo hi)
  | .split axis midpoint lower upper =>
      CertificateTree.check e c lo (Function.update hi axis midpoint) lower &&
      CertificateTree.check e c (Function.update lo axis midpoint) hi upper

theorem CertificateTree.valid_of_check {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (h : tree.check e c lo hi=true) : tree.valid e c lo hi := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    simpa [CertificateTree.check,CertificateTree.valid,Bool.and_eq_true_iff,and_assoc] using h
  | split axis midpoint lower upper ihL ihU =>
    have both := Bool.and_eq_true_iff.mp h
    exact ⟨ihL both.1,ihU both.2⟩

theorem CertificateTree.sound_checked {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Set.Icc 0 1) (h : tree.check e c lo hi=true) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) :=
  CertificateTree.sound hc (CertificateTree.valid_of_check h)


end HlawkaDualHalfFarRational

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

open Set HlawkaDualHalfFar HlawkaDualHalfTiltedMix
open scoped BigOperators

namespace HlawkaDualHalfRelativeFaces

set_option autoImplicit false

private noncomputable def relativeMoment (p c : ℝ) (z a : Fin 3→ℝ) : Prop :=
  (∑ i,perspective p (pairedProfile a i) (pairedProfile (fun j ↦ a j*z j) i))≤
    (1-c)*(∑ i,a i*|z i|^p)+(1+c)*|(∑ i,a i*z i)|^p

private theorem cube_gap_iff {p e c : ℝ} {u : Fin 4→ℝ} (positive : ∀ i,0<lightMass e u i) :
    0≤cubeGap p e c u ↔ relativeMoment p c (ray u) (lightMass e u) := by
  have normalize (i : Fin 3) : lightValue e u i/lightMass e u i=ray u i := by
    simp [lightValue,(positive i).ne']
  have row (i : Fin 3) : perspective p (lightMass e u i) (lightValue e u i)=lightMass e u i*|ray u i|^p := by
    unfold perspective
    rw [normalize i]
  have last : perspective p 1 (∑ i,lightValue e u i)=|(∑ i,lightMass e u i*ray u i)|^p := by
    simp [perspective,lightValue]
  have positive_sum :
      (∑ i,relativeCoeff c i*perspective p (cubePositiveMass e u i) (cubePositiveValue e u i))=
      (1-c)*(∑ i,lightMass e u i*|ray u i|^p)+(1+c)*|(∑ i,lightMass e u i*ray u i)|^p := by
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    change (1-c)*perspective p (lightMass e u 0) (lightValue e u 0)+
      (1-c)*perspective p (lightMass e u 1) (lightValue e u 1)+
      (1-c)*perspective p (lightMass e u 2) (lightValue e u 2)+(1+c)*perspective p 1 (∑ i,lightValue e u i)=_
    rw [row 0,row 1,row 2,last]
    ring
  have values : lightValue e u=(fun i ↦ lightMass e u i*ray u i) := rfl
  simp only [cubeGap,relativeMoment,sub_nonneg,positive_sum,cubePairMass,cubePairValue,values]

private theorem relative_mix {p c η l r : ℝ} (hp : 1≤p) (hη : 0<η)
    {a b z : Fin 3→ℝ} (hl : 0≤l) (hr : 0≤r) (hMix : l+r=1)
    (ha : ∀ i,η≤a i) (hb : ∀ i,η≤b i)
    (mean : (∑ i,a i*z i)=∑ i,b i*z i)
    (left : relativeMoment p c z a) (right : relativeMoment p c z b) :
    relativeMoment p c z (fun i ↦ l*a i+r*b i) := by
  let u := fun i ↦ l*a i+r*b i
  let m := ∑ i,a i*z i
  let rows (v : Fin 3→ℝ) := ∑ i,v i*|z i|^p
  let pairs (v : Fin 3→ℝ) := ∑ i,perspective p (pairedProfile v i) (pairedProfile (fun j ↦ v j*z j) i)
  have positive {v : Fin 3→ℝ} (hV : ∀ i,η≤v i) (i : Fin 3) : 0<pairedProfile v i := by
    fin_cases i <;> simp [pairedProfile] <;> linarith only [hη,hV 0,hV 1,hV 2]
  have mass (i : Fin 3) : pairedProfile u i=l*pairedProfile a i+r*pairedProfile b i := by
    fin_cases i <;> simp [u,pairedProfile] <;> ring
  have values (i : Fin 3) : pairedProfile (fun j ↦ u j*z j) i =
      l*pairedProfile (fun j ↦ a j*z j) i+r*pairedProfile (fun j ↦ b j*z j) i := by
    fin_cases i <;> simp [u,pairedProfile] <;> ring
  have hPairs : pairs u≤l*pairs a+r*pairs b := by
    unfold pairs
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mass i,values i]
    exact perspective_two hp hl hr hMix (positive ha i) (positive hb i)
  have hRows : rows u=l*rows a+r*rows b := by
    simp only [rows,u,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  have hMean : (∑ i,u i*z i)=m := by
    calc
      _ = l*(∑ i,a i*z i)+r*(∑ i,b i*z i) := by
        simp only [u,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
      _ = _ := by rw [← mean,← add_mul,hMix,one_mul]
  have right' : pairs b≤(1-c)*rows b+(1+c)*|m|^p := by
    change pairs b≤(1-c)*rows b+(1+c)*|(∑ i,b i*z i)|^p at right
    simpa only [m,← mean] using right
  change pairs u≤(1-c)*rows u+(1+c)*|(∑ i,u i*z i)|^p
  rw [hMean]
  calc
    _ ≤ l*pairs a+r*pairs b := hPairs
    _ ≤ l*((1-c)*rows a+(1+c)*|m|^p)+r*((1-c)*rows b+(1+c)*|m|^p) :=
      add_le_add (mul_le_mul_of_nonneg_left left hl) (mul_le_mul_of_nonneg_left right' hr)
    _ = _ := by rw [hRows]; linear_combination ((1+c)*|m|^p)*hMix

theorem covered_relative_from_faces {e c : ℝ} (he : 0<e) (he₁ : e<1/3)
    (first : CoveredBox e c ![0,0,-1,0] ![0,1,1/2,1])
    (second : CoveredBox e c ![0,0,-1,0] ![1,0,1/2,1])
    (third : CoveredBox e c ![0,1,-1,0] ![1,1,1/2,1]) :
    CoveredBox e c ![0,0,-1,0] ![1,1,1/2,1] := by
  intro p hp u hu
  have hp₁ : 1≤p := by linarith only [hp.1]
  let a := lightMass e u
  let x := u 2
  let y := u 2+(1-u 2)*u 3
  have hr : u 0∈Icc (0:ℝ) 1 := hu 0
  have hs : u 1∈Icc (0:ℝ) 1 := hu 1
  have hx : x∈Icc (-1:ℝ) (1/2) := hu 2
  have ht : u 3∈Icc (0:ℝ) 1 := hu 3
  have den : 0<1-3*e := by linarith only [he₁]
  have xBelow : x≤1 := hx.2.trans (by norm_num)
  have hxy : x≤y := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr xBelow) ht.1)
  have hy : y≤1 := by
    have bound := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr xBelow)
    dsimp only [y,x] at *
    linarith only [bound]
  have weights (i : Fin 3) : e≤a i := by
    fin_cases i
    · exact le_add_of_nonneg_right (mul_nonneg den.le hr.1)
    · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg den.le (sub_nonneg.mpr hr.2)) hs.1)
    · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg den.le (sub_nonneg.mpr hr.2)) (sub_nonneg.mpr hs.2))
  have mass : a 0+a 1+a 2=1 := by simpa only [a,Fin.sum_univ_three] using lightMass_total e u
  have rows : (![a 0,a 1,a 2]:Fin 3→ℝ)=a := by funext i; fin_cases i <;> rfl
  apply (cube_gap_iff (fun i ↦ he.trans_le (weights i))).2
  change relativeMoment p c ![x,y,1] a
  rw [← rows]
  refine of_eta_weight_faces (relativeMoment p c ![x,y,1]) hxy hy ?_ ?_ (weights 0) (weights 1) (weights 2) mass
  · intro l r v z hl hr hMix hv hz _ _ eq pos₁ pos₂
    exact relative_mix hp₁ he hl hr hMix hv hz eq pos₁ pos₂
  intro A B D hA hB hD total edge
  let α := (A-e)/(1-3*e)
  let β := (B-e)/(1-3*e)
  have hα : α∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hA) den.le,(div_le_one den).2 (by linarith only [total,hB,hD])⟩
  have hβ : β∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hB) den.le,(div_le_one den).2 (by linarith only [total,hA,hD])⟩
  have eA : e+(1-3*e)*α=A := by dsimp only [α]; rw [mul_comm (1-3*e),div_mul_cancel₀ _ den.ne']; ring
  have eB : e+(1-3*e)*β=B := by dsimp only [β]; rw [mul_comm (1-3*e),div_mul_cancel₀ _ den.ne']; ring
  have otherA : e+(1-3*e)*(1-α)=1-e-A := by linarith only [eA,mul_sub (1-3*e) 1 α]
  have otherB : e+(1-3*e)*(1-β)=1-e-B := by linarith only [eB,mul_sub (1-3*e) 1 β]
  have convertFace (r s : ℝ) (shape : lightMass e ![r,s,x,u 3]=![A,B,D])
      (gap : 0≤cubeGap p e c ![r,s,x,u 3]) : relativeMoment p c ![x,y,1] ![A,B,D] := by
    have weight (i : Fin 3) : 0<lightMass e ![r,s,x,u 3] i := by
      rw [shape]
      fin_cases i <;> exact he.trans_le (by assumption)
    have rays : ray (![r,s,x,u 3]:Fin 4→ℝ)=![x,y,1] := by funext i; fin_cases i <;> rfl
    simpa only [shape,rays] using (cube_gap_iff weight).1 gap
  rcases edge with eq|eq|eq
  · apply convertFace 0 β
    · funext i; fin_cases i <;> simp [lightMass,eB,otherB] <;> linarith only [total,eq]
    · apply first p hp _
      intro i
      fin_cases i
      · exact ⟨le_rfl,le_rfl⟩
      · exact hβ
      · exact hx
      · exact ht
  · apply convertFace α 0
    · funext i; fin_cases i <;> simp [lightMass,eA,otherA] <;> linarith only [total,eq]
    · apply second p hp _
      intro i
      fin_cases i
      · exact hα
      · exact ⟨le_rfl,le_rfl⟩
      · exact hx
      · exact ht
  · apply convertFace α 1
    · funext i; fin_cases i <;> simp [lightMass,eA,otherA] <;> linarith only [total,eq]
    · apply third p hp _
      intro i
      fin_cases i
      · exact hα
      · exact ⟨le_rfl,le_rfl⟩
      · exact hx
      · exact ht


end HlawkaDualHalfRelativeFaces

end
open HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfRelativeFaces

open scoped BigOperators

set_option maxHeartbeats 0

namespace HlawkaHalfMinSixRelativeFace0Part000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) 1 (1/2 : ℚ)) 2 (-1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,0,-1,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,0,-1,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1/2,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1/2,-1/4,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![0,1/2,-1/4,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p022).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part000

namespace HlawkaHalfMinSixRelativeFace0Part001
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) 1 (1/2 : ℚ)) 1 (1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,0,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,0,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1/4,1/2,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1/4,1/2,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1/4,0] : Fin 4 → ℝ) i) ((![0,1/4,1/2,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p019).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part001

namespace HlawkaHalfMinSixRelativeFace0Part002
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 1 (1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) 1 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1/4,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1/4,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1/2,1/2,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1/2,1/2,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/4,-1/4,0] : Fin 4 → ℝ) i) ((![0,1/2,1/2,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p024).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part002

namespace HlawkaHalfMinSixRelativeFace0Part003
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) 2 (-1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1/2,-1,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1/2,-1,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1,-1/4,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,0] : Fin 4 → ℝ) i) ((![0,1,-1/4,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p017).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part003

namespace HlawkaHalfMinSixRelativeFace0Part004
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 1 (1/2 : ℚ)) 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) 2 (1/8 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1/2,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1/2,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1,1/8,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1,1/8,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1/4,0] : Fin 4 → ℝ) i) ((![0,1,1/8,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p023).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part004

namespace HlawkaHalfMinSixRelativeFace0Part005
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 1 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) 1 (3/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1/2,1/8,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1/2,1/8,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,3/4,1/2,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,3/4,1/2,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,1/8,0] : Fin 4 → ℝ) i) ((![0,3/4,1/2,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p025).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part005

namespace HlawkaHalfMinSixRelativeFace0Part006
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 1 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) 1 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,3/4,1/8,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,3/4,1/8,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1,1/2,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1,1/2,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,3/4,1/8,0] : Fin 4 → ℝ) i) ((![0,1,1/2,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p015).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part006

namespace HlawkaHalfMinSixRelativeFace0Part007
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 1 (1/2 : ℚ)) 2 (-1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,0,-1,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,0,-1,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1/2,-1/4,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1/2,-1/4,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,1/2] : Fin 4 → ℝ) i) ((![0,1/2,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p021).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part007

namespace HlawkaHalfMinSixRelativeFace0Part008
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 1 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,0,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,0,-1/4,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1/2,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1/2,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![0,1/2,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p004
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part008

namespace HlawkaHalfMinSixRelativeFace0Part009
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (3/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1/2,-1,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1/2,-1,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1,1/2,3/4]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1,1/2,3/4]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,1/2] : Fin 4 → ℝ) i) ((![0,1,1/2,3/4] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p003
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part009

namespace HlawkaHalfMinSixRelativeFace0Part010
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 1 (1/2 : ℚ)) 3 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1/2,-1,3/4]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1/2,-1,3/4]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![0,1,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![0,1,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1,3/4] : Fin 4 → ℝ) i) ((![0,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p016).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace0Part010

namespace HlawkaHalfMinSixRelativeFace1Part000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,0,-1,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,0,-1,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/2,0,-1/4,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/2,0,-1/4,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1/2,0,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p020).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part000

namespace HlawkaHalfMinSixRelativeFace1Part001
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 0 (1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,0,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,0,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/4,0,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/4,0,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1/4,0] : Fin 4 → ℝ) i) ((![1/4,0,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p000
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part001

namespace HlawkaHalfMinSixRelativeFace1Part002
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/4,0,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/4,0,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/2,0,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/2,0,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,0,-1/4,0] : Fin 4 → ℝ) i) ((![1/2,0,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p008
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part002

namespace HlawkaHalfMinSixRelativeFace1Part003
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (3/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/2,0,-1,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/2,0,-1,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![3/4,0,-1/4,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![3/4,0,-1/4,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-1,0] : Fin 4 → ℝ) i) ((![3/4,0,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p025).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part003

namespace HlawkaHalfMinSixRelativeFace1Part004
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 2 (-5/8 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,0,-1,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,0,-1,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,0,-5/8,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,0,-5/8,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-1,0] : Fin 4 → ℝ) i) ((![1,0,-5/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p019).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part004

namespace HlawkaHalfMinSixRelativeFace1Part005
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (-5/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,0,-5/8,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,0,-5/8,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,0,-1/4,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,0,-1/4,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-5/8,0] : Fin 4 → ℝ) i) ((![1,0,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p013
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part005

namespace HlawkaHalfMinSixRelativeFace1Part006
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 0 (3/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/2,0,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/2,0,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![3/4,0,1/8,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![3/4,0,1/8,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-1/4,0] : Fin 4 → ℝ) i) ((![3/4,0,1/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p020).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part006

namespace HlawkaHalfMinSixRelativeFace1Part007
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 0 (7/8 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,0,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,0,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![7/8,0,1/8,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![7/8,0,1/8,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-1/4,0] : Fin 4 → ℝ) i) ((![7/8,0,1/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p029
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part007

namespace HlawkaHalfMinSixRelativeFace1Part008
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 3 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![7/8,0,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![7/8,0,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,0,1/8,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,0,1/8,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,0,-1/4,0] : Fin 4 → ℝ) i) ((![1,0,1/8,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p012).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part008

namespace HlawkaHalfMinSixRelativeFace1Part009
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 2 (-1/16 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![7/8,0,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![7/8,0,-1/4,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,0,-1/16,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,0,-1/16,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,0,-1/4,1/2] : Fin 4 → ℝ) i) ((![1,0,-1/16,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p007
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part009

namespace HlawkaHalfMinSixRelativeFace1Part010
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 3 (1/2 : ℚ)) 2 (-1/16 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![7/8,0,-1/16,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![7/8,0,-1/16,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,0,1/8,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,0,1/8,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,0,-1/16,1/2] : Fin 4 → ℝ) i) ((![1,0,1/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p018).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part010

namespace HlawkaHalfMinSixRelativeFace1Part011
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (3/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/2,0,1/8,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/2,0,1/8,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![3/4,0,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![3/4,0,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,1/8,0] : Fin 4 → ℝ) i) ((![3/4,0,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p018).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part011

namespace HlawkaHalfMinSixRelativeFace1Part012
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (5/16 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,0,1/8,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,0,1/8,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,0,5/16,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,0,5/16,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,1/8,0] : Fin 4 → ℝ) i) ((![1,0,5/16,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p021).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part012

namespace HlawkaHalfMinSixRelativeFace1Part013
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) 0 (3/4 : ℚ)) 2 (5/16 : ℚ))
private def boxUpper : Fin 4 → ℚ := ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)]
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,0,5/16,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,0,5/16,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,0,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,0,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,5/16,0] : Fin 4 → ℝ) i) ((![1,0,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p001
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace1Part013

namespace HlawkaHalfMinSixRelativeFace2Part000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)]
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 3 (1/2 : ℚ)) 0 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1,-1,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1,-1,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/2,1,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/2,1,-1/4,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1,0] : Fin 4 → ℝ) i) ((![1/2,1,-1/4,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p026).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part000

namespace HlawkaHalfMinSixRelativeFace2Part001
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 3 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/2,1,-1,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/2,1,-1,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,1,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,1,-1/4,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1,-1,0] : Fin 4 → ℝ) i) ((![1,1,-1/4,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p028).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part001

namespace HlawkaHalfMinSixRelativeFace2Part002
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1,-1,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1,-1,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/4,1,-1/4,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/4,1,-1/4,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1,1/2] : Fin 4 → ℝ) i) ((![1/4,1,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p023).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part002

namespace HlawkaHalfMinSixRelativeFace2Part003
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 0 (1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/4,1,-1,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/4,1,-1,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/2,1,-1/4,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/2,1,-1/4,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,1,-1,1/2] : Fin 4 → ℝ) i) ((![1/2,1,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p024).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part003

namespace HlawkaHalfMinSixRelativeFace2Part004
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 0 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (3/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/2,1,-1,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/2,1,-1,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![3/4,1,-1/4,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![3/4,1,-1/4,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1,-1,1/2] : Fin 4 → ℝ) i) ((![3/4,1,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p022).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part004

namespace HlawkaHalfMinSixRelativeFace2Part005
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 2 (-5/8 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,1,-1,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,1,-1,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,1,-5/8,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,1,-5/8,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1,-1,1/2] : Fin 4 → ℝ) i) ((![1,1,-5/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p016).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part005

namespace HlawkaHalfMinSixRelativeFace2Part006
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (-5/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,1,-5/8,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,1,-5/8,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,1,-1/4,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,1,-1/4,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1,-5/8,1/2] : Fin 4 → ℝ) i) ((![1,1,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p009
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part006

namespace HlawkaHalfMinSixRelativeFace2Part007
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 3 (1/2 : ℚ)) 2 (1/8 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/2,1,1/8,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/2,1,1/8,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1/4,0] : Fin 4 → ℝ) i) ((![1/2,1,1/8,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p015).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part007

namespace HlawkaHalfMinSixRelativeFace2Part008
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 3 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1,1/8,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1,1/8,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/2,1,1/2,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/2,1,1/2,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,1/8,0] : Fin 4 → ℝ) i) ((![1/2,1,1/2,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p006
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part008

namespace HlawkaHalfMinSixRelativeFace2Part009
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 0 (1/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![0,1,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![0,1,-1/4,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/4,1,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/4,1,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1,-1/4,1/2] : Fin 4 → ℝ) i) ((![1/4,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p010
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part009

namespace HlawkaHalfMinSixRelativeFace2Part010
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 3 (1/2 : ℚ)) 0 (1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/4,1,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/4,1,-1/4,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1/2,1,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1/2,1,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,1,-1/4,1/2] : Fin 4 → ℝ) i) ((![1/2,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p011
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part010

namespace HlawkaHalfMinSixRelativeFace2Part011
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 3 (1/2 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/2,1,-1/4,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/2,1,-1/4,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,1,1/8,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,1,1/8,1/2]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1,-1/4,0] : Fin 4 → ℝ) i) ((![1,1,1/8,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p017).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part011

namespace HlawkaHalfMinSixRelativeFace2Part012
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 0 (3/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/2,1,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/2,1,-1/4,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![3/4,1,1/8,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![3/4,1,1/8,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1,-1/4,1/2] : Fin 4 → ℝ) i) ((![3/4,1,1/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p027).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part012

namespace HlawkaHalfMinSixRelativeFace2Part013
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 3 (1/2 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 0 (7/8 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,1,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,1,-1/4,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![7/8,1,1/8,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![7/8,1,1/8,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1,-1/4,1/2] : Fin 4 → ℝ) i) ((![7/8,1,1/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p028).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part013

namespace HlawkaHalfMinSixRelativeFace2Part014
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 3 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 2 (-1/16 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![7/8,1,-1/4,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![7/8,1,-1/4,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,1,-1/16,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,1,-1/16,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,1,-1/4,1/2] : Fin 4 → ℝ) i) ((![1,1,-1/16,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p005
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part014

namespace HlawkaHalfMinSixRelativeFace2Part015
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 3 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 2 (-1/16 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![7/8,1,-1/16,1/2]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![7/8,1,-1/16,1/2]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,1,1/8,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,1,1/8,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,1,-1/16,1/2] : Fin 4 → ℝ) i) ((![1,1,1/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p027).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part015

namespace HlawkaHalfMinSixRelativeFace2Part016
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (3/4 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![1/2,1,1/8,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![1/2,1,1/8,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![3/4,1,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![3/4,1,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1,1/8,0] : Fin 4 → ℝ) i) ((![3/4,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p002
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part016

namespace HlawkaHalfMinSixRelativeFace2Part017
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (5/16 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,1,1/8,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,1,1/8,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,1,5/16,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,1,5/16,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1,1/8,0] : Fin 4 → ℝ) i) ((![1,1,5/16,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p014
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part017

namespace HlawkaHalfMinSixRelativeFace2Part018
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ)) 0 (3/4 : ℚ)) 2 (5/16 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (7/8 : ℚ))
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![3/4,1,5/16,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![3/4,1,5/16,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![7/8,1,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![7/8,1,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1,5/16,0] : Fin 4 → ℝ) i) ((![7/8,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p026).2
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part018

namespace HlawkaHalfMinSixRelativeFace2Part019
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ)) 0 (3/4 : ℚ)) 2 (5/16 : ℚ)) 0 (7/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]
private theorem hEta : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
private theorem hReserve : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) := by
  have loCastQ : boxLower=(![7/8,1,5/16,0]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have loCast : realVector boxLower=(![7/8,1,5/16,0]:Fin 4→ℝ) := by
    rw [loCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCastQ : boxUpper=(![1,1,1/2,1]:Fin 4→ℚ) := by
    funext i; fin_cases i <;> decide +kernel
  have hiCast : realVector boxUpper=(![1,1,1/2,1]:Fin 4→ℝ) := by
    rw [hiCastQ]
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,1,5/16,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p012).1
  simpa only [CoveredBox,loCast,hiCast,hEta,hReserve,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using port
end HlawkaHalfMinSixRelativeFace2Part019

section
namespace HlawkaHalfMinSixRelativeFace0
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem certified : CoveredBox ((6/53 : ℚ) : ℝ) ((1/50 : ℚ) : ℝ) (realVector ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]) (realVector ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]) :=
  (covered_rational_split (midpoint := (1/2 : ℚ)) 3
    (covered_rational_split (midpoint := (1/2 : ℚ)) 1
      (covered_rational_split (midpoint := (-1/4 : ℚ)) 2
        HlawkaHalfMinSixRelativeFace0Part000.certified
        (covered_rational_split (midpoint := (1/4 : ℚ)) 1
          HlawkaHalfMinSixRelativeFace0Part001.certified
          HlawkaHalfMinSixRelativeFace0Part002.certified))
      (covered_rational_split (midpoint := (-1/4 : ℚ)) 2
        HlawkaHalfMinSixRelativeFace0Part003.certified
        (covered_rational_split (midpoint := (1/8 : ℚ)) 2
          HlawkaHalfMinSixRelativeFace0Part004.certified
          (covered_rational_split (midpoint := (3/4 : ℚ)) 1
            HlawkaHalfMinSixRelativeFace0Part005.certified
            HlawkaHalfMinSixRelativeFace0Part006.certified))))
    (covered_rational_split (midpoint := (1/2 : ℚ)) 1
      (covered_rational_split (midpoint := (-1/4 : ℚ)) 2
        HlawkaHalfMinSixRelativeFace0Part007.certified
        HlawkaHalfMinSixRelativeFace0Part008.certified)
      (covered_rational_split (midpoint := (3/4 : ℚ)) 3
        HlawkaHalfMinSixRelativeFace0Part009.certified
        HlawkaHalfMinSixRelativeFace0Part010.certified)))

end HlawkaHalfMinSixRelativeFace0
end


section
namespace HlawkaHalfMinSixRelativeFace1
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem certified : CoveredBox ((6/53 : ℚ) : ℝ) ((1/50 : ℚ) : ℝ) (realVector ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]) (realVector ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)]) :=
  (covered_rational_split (midpoint := (1/2 : ℚ)) 0
    (covered_rational_split (midpoint := (-1/4 : ℚ)) 2
      HlawkaHalfMinSixRelativeFace1Part000.certified
      (covered_rational_split (midpoint := (1/4 : ℚ)) 0
        HlawkaHalfMinSixRelativeFace1Part001.certified
        HlawkaHalfMinSixRelativeFace1Part002.certified))
    (covered_rational_split (midpoint := (-1/4 : ℚ)) 2
      (covered_rational_split (midpoint := (3/4 : ℚ)) 0
        HlawkaHalfMinSixRelativeFace1Part003.certified
        (covered_rational_split (midpoint := (-5/8 : ℚ)) 2
          HlawkaHalfMinSixRelativeFace1Part004.certified
          HlawkaHalfMinSixRelativeFace1Part005.certified))
      (covered_rational_split (midpoint := (1/8 : ℚ)) 2
        (covered_rational_split (midpoint := (3/4 : ℚ)) 0
          HlawkaHalfMinSixRelativeFace1Part006.certified
          (covered_rational_split (midpoint := (7/8 : ℚ)) 0
            HlawkaHalfMinSixRelativeFace1Part007.certified
            (covered_rational_split (midpoint := (1/2 : ℚ)) 3
              HlawkaHalfMinSixRelativeFace1Part008.certified
              (covered_rational_split (midpoint := (-1/16 : ℚ)) 2
                HlawkaHalfMinSixRelativeFace1Part009.certified
                HlawkaHalfMinSixRelativeFace1Part010.certified))))
        (covered_rational_split (midpoint := (3/4 : ℚ)) 0
          HlawkaHalfMinSixRelativeFace1Part011.certified
          (covered_rational_split (midpoint := (5/16 : ℚ)) 2
            HlawkaHalfMinSixRelativeFace1Part012.certified
            HlawkaHalfMinSixRelativeFace1Part013.certified)))))

end HlawkaHalfMinSixRelativeFace1
end


section
namespace HlawkaHalfMinSixRelativeFace2
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem certified : CoveredBox ((6/53 : ℚ) : ℝ) ((1/50 : ℚ) : ℝ) (realVector ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)]) (realVector ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)]) :=
  (covered_rational_split (midpoint := (-1/4 : ℚ)) 2
    (covered_rational_split (midpoint := (1/2 : ℚ)) 3
      (covered_rational_split (midpoint := (1/2 : ℚ)) 0
        HlawkaHalfMinSixRelativeFace2Part000.certified
        HlawkaHalfMinSixRelativeFace2Part001.certified)
      (covered_rational_split (midpoint := (1/2 : ℚ)) 0
        (covered_rational_split (midpoint := (1/4 : ℚ)) 0
          HlawkaHalfMinSixRelativeFace2Part002.certified
          HlawkaHalfMinSixRelativeFace2Part003.certified)
        (covered_rational_split (midpoint := (3/4 : ℚ)) 0
          HlawkaHalfMinSixRelativeFace2Part004.certified
          (covered_rational_split (midpoint := (-5/8 : ℚ)) 2
            HlawkaHalfMinSixRelativeFace2Part005.certified
            HlawkaHalfMinSixRelativeFace2Part006.certified))))
    (covered_rational_split (midpoint := (1/2 : ℚ)) 0
      (covered_rational_split (midpoint := (1/2 : ℚ)) 3
        (covered_rational_split (midpoint := (1/8 : ℚ)) 2
          HlawkaHalfMinSixRelativeFace2Part007.certified
          HlawkaHalfMinSixRelativeFace2Part008.certified)
        (covered_rational_split (midpoint := (1/4 : ℚ)) 0
          HlawkaHalfMinSixRelativeFace2Part009.certified
          HlawkaHalfMinSixRelativeFace2Part010.certified))
      (covered_rational_split (midpoint := (1/8 : ℚ)) 2
        (covered_rational_split (midpoint := (1/2 : ℚ)) 3
          HlawkaHalfMinSixRelativeFace2Part011.certified
          (covered_rational_split (midpoint := (3/4 : ℚ)) 0
            HlawkaHalfMinSixRelativeFace2Part012.certified
            (covered_rational_split (midpoint := (7/8 : ℚ)) 0
              HlawkaHalfMinSixRelativeFace2Part013.certified
              (covered_rational_split (midpoint := (-1/16 : ℚ)) 2
                HlawkaHalfMinSixRelativeFace2Part014.certified
                HlawkaHalfMinSixRelativeFace2Part015.certified))))
        (covered_rational_split (midpoint := (3/4 : ℚ)) 0
          HlawkaHalfMinSixRelativeFace2Part016.certified
          (covered_rational_split (midpoint := (5/16 : ℚ)) 2
            HlawkaHalfMinSixRelativeFace2Part017.certified
            (covered_rational_split (midpoint := (7/8 : ℚ)) 0
              HlawkaHalfMinSixRelativeFace2Part018.certified
              HlawkaHalfMinSixRelativeFace2Part019.certified))))))

end HlawkaHalfMinSixRelativeFace2
end


namespace MinSixRelativeCast0
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hReserve : ((1/50:ℚ):ℝ)=(1/50:ℝ) := by norm_num
theorem toReal : CoveredBox (6/53) (1/50) ![0,0,-1,0] ![0,1,1/2,1] := by
  have loCast : realVector ![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![0,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]=(![0,1,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  simpa only [loCast,hiCast,hEta,hReserve] using HlawkaHalfMinSixRelativeFace0.certified
end MinSixRelativeCast0

namespace MinSixRelativeCast1
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hReserve : ((1/50:ℚ):ℝ)=(1/50:ℝ) := by norm_num
theorem toReal : CoveredBox (6/53) (1/50) ![0,0,-1,0] ![1,0,1/2,1] := by
  have loCast : realVector ![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![0,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(1:ℚ),(0:ℚ),(1/2:ℚ),(1:ℚ)]=(![1,0,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  simpa only [loCast,hiCast,hEta,hReserve] using HlawkaHalfMinSixRelativeFace1.certified
end MinSixRelativeCast1

namespace MinSixRelativeCast2
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hReserve : ((1/50:ℚ):ℝ)=(1/50:ℝ) := by norm_num
theorem toReal : CoveredBox (6/53) (1/50) ![0,1,-1,0] ![1,1,1/2,1] := by
  have loCast : realVector ![(0:ℚ),(1:ℚ),(-1:ℚ),(0:ℚ)]=(![0,1,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(1:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]=(![1,1,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  simpa only [loCast,hiCast,hEta,hReserve] using HlawkaHalfMinSixRelativeFace2.certified
end MinSixRelativeCast2

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,0] : Fin 4 → ℝ) i) ((![1,1,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have covered := covered_relative_from_faces (by norm_num : (0:ℝ)<6/53) (by norm_num)
    MinSixRelativeCast0.toReal MinSixRelativeCast1.toReal MinSixRelativeCast2.toReal
  exact covered

#print axioms solution
