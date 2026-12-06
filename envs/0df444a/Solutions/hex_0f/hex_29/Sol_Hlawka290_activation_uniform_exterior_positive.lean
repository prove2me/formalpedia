-- Prove2me | solution 1 for Hlawka290.activation_uniform_exterior_positive
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T18:07:29.383672+00:00
-- url     : https://prove2.me/submissions/7de6dc1b-5e82-4b8e-8edc-c7dd89967c40

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Theorems.hex_1b.hex_d6.Thm_HlawkaSchatten_LpThreshold_uniform_far_ray_first_band
import Theorems.hex_b9.hex_85.Thm_HlawkaSchatten_LpThreshold_uniform_far_ray_second_band
import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal
open HlawkaSchatten
open HlawkaSchatten.DiagonalCutoff4

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false


section
namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

theorem moment_convex {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  simp only [smul_eq_mul,moment]
  have h : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*a) (t*b)
  have hj := (convexOn_rpow hq).2
    (show |a| ∈ Ici 0 from abs_nonneg a) (show |b| ∈ Ici 0 from abs_nonneg b) hs ht hst
  exact (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)).trans hj

theorem moment_even (q x : ℝ) : moment q (-x) = moment q x := by
  simp [moment]

private theorem paired_mean_of_order {q a b m : ℝ} (hq : 1 ≤ q) (ham : a ≤ m) (hmb : m ≤ b) :
    moment q m + moment q (a+b-m) ≤ moment q a+moment q b := by
  by_cases he : a=b
  · subst b
    have hm : m=a := le_antisymm hmb ham
    rw [hm,show a+a-a=a by ring]
  have hab : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ham.trans hmb) he)
  let t := (m-a)/(b-a)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ham) hab.le
  have h1 : t ≤ 1 := (div_le_iff₀ hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (sub_nonneg.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    h0 (sub_nonneg.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul, ha] at hC
  simp only [smul_eq_mul, hb] at hD
  linarith only [hC,hD]

private theorem paired_mean {q a b m : ℝ} (hq : 1 ≤ q) (hmin : min a b ≤ m) (hmax : m ≤ max a b) :
    moment q m+moment q (a+b-m) ≤ moment q a+moment q b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    exact paired_mean_of_order hq hmin hmax
  · rw [min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax
    have hh := paired_mean_of_order hq hmin hmax
    rw [add_comm b a,add_comm (moment q b) (moment q a)] at hh
    exact hh

theorem median_exists (a b c : ℝ) :
    ∃ m : ℝ, (min a b ≤ m ∧ m ≤ max a b) ∧
      (min a c ≤ m ∧ m ≤ max a c) ∧ (min b c ≤ m ∧ m ≤ max b c) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨b,⟨(min_le_right ..),le_max_right ..⟩,
        ⟨(min_le_left ..).trans hab,hbc.trans (le_max_right ..)⟩,
        ⟨min_le_left ..,le_max_left ..⟩⟩
    · rcases le_total a c with hac | hca
      · exact ⟨c,⟨(min_le_left ..).trans hac,hcb.trans (le_max_right ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
          ⟨(min_le_right ..).trans hca,hab.trans (le_max_left ..)⟩⟩
  · rcases le_total a c with hac | hca
    · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
        ⟨(min_le_left ..).trans hba,hac.trans (le_max_right ..)⟩⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨c,⟨(min_le_right ..).trans hbc,hca.trans (le_max_left ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨b,⟨min_le_right ..,le_max_right ..⟩,
          ⟨(min_le_right ..).trans hcb,hba.trans (le_max_left ..)⟩,
          ⟨min_le_left ..,le_max_left ..⟩⟩

theorem half_weight_scalar_budget {q a b c w1 w2 w3 : ℝ} (hq : 1 ≤ q)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w1+w2+w3=1/2) :
    ∃ h : ℝ, (1/2)*moment q ((a+b+c-h)/2) + w1*moment q ((a-b-c-h)/2)
      + w2*moment q ((-a+b-c-h)/2) + w3*moment q ((-a-b+c-h)/2) ≤
      (w2+w3)*moment q a+(w1+w3)*moment q b+(w1+w2)*moment q c := by
  obtain ⟨m,hab,hac,hbc⟩ := median_exists a b c
  refine ⟨a+b+c-2*m, ?_⟩
  rw [show (a+b+c-(a+b+c-2*m))/2=m by ring,
      show (a-b-c-(a+b+c-2*m))/2= -(b+c-m) by ring,
      show (-a+b-c-(a+b+c-2*m))/2= -(a+c-m) by ring,
      show (-a-b+c-(a+b+c-2*m))/2= -(a+b-m) by ring]
  simp only [moment_even]
  have h1 := mul_le_mul_of_nonneg_left (paired_mean hq hbc.1 hbc.2) hw1
  have h2 := mul_le_mul_of_nonneg_left (paired_mean hq hac.1 hac.2) hw2
  have h3 := mul_le_mul_of_nonneg_left (paired_mean hq hab.1 hab.2) hw3
  rw [← hsum]
  linarith only [h1,h2,h3]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 3000000

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_mono {q : ℝ} (hq : 1≤q) : Monotone (signedMoment q) := by
  intro s t h
  unfold signedMoment
  have hp : 0≤q-1 := sub_nonneg.mpr hq
  by_cases hs : 0≤s
  · rw [if_pos hs,if_pos (hs.trans h)]
    exact Real.rpow_le_rpow hs h hp
  · by_cases ht : 0≤t
    · rw [if_neg hs,if_pos ht]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (by linarith only [hs]) _)).trans
        (Real.rpow_nonneg ht _)
    · rw [if_neg hs,if_neg ht]
      exact neg_le_neg (Real.rpow_le_rpow (by linarith only [ht]) (by linarith only [h]) hp)

private theorem affinePower_line_deriv {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) (x y r : ℝ) :
    HasDerivAt (fun t => affinePowerSum q w c u v (t*x) (t*y))
      (q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
           y*affinePowerPartial q w c u v v (r*x) (r*y))) r := by
  have H (i : ι) :
      HasDerivAt (fun t => w i*moment q (c i+u i*(t*x)+v i*(t*y)))
        (w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y))) r := by
    have h₁ := ((hasDerivAt_id r).mul_const x).const_mul (u i) |>.const_add (c i)
    have h₂ := ((hasDerivAt_id r).mul_const y).const_mul (v i)
    simpa only [Function.comp_apply,Pi.add_apply,id_eq,one_mul] using
      ((hasDerivAt_moment hq _).comp r (h₁.add h₂)).const_mul (w i)
  have Hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)
  have hder : (∑ i,w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y)))=
      q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
          y*affinePowerPartial q w c u v v (r*x) (r*y)) := by
    unfold affinePowerPartial
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hder] at Hsum
  exact Hsum

theorem affinePowerSum_le_midpoint {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) {rx ry lx ly x y : ℝ}
    (hlx : 0≤lx) (hly : 0≤ly) (hx : |x|≤rx) (hy : |y|≤ry)
    (gx : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v u a b|≤lx)
    (gy : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v v a b|≤ly) :
    affinePowerSum q w c u v x y≤affinePowerSum q w c u v 0 0+q*(rx*lx+ry*ly) := by
  let F (t : ℝ) := affinePowerSum q w c u v (t*x) (t*y)
  obtain ⟨t,ht,hder⟩ := exists_deriv_eq_slope F (show (0:ℝ)<1 by norm_num)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).continuousAt.continuousWithinAt)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).differentiableAt.differentiableWithinAt)
  rw [(affinePower_line_deriv hq w c u v x y t).deriv] at hder
  have hscale (z R : ℝ) (h : |z|≤R) : |t*z|≤R := by
    rw [abs_mul,abs_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg z)).trans_eq (one_mul _)|>.trans h
  have Hx := gx _ _ (hscale _ _ hx) (hscale _ _ hy)
  have Hy := gy _ _ (hscale _ _ hx) (hscale _ _ hy)
  have hprod (z a L R : ℝ) (hz : |z|≤R) (ha : |a|≤L) (hL : 0≤L) : z*a≤R*L := by
    calc
      z*a ≤ |z*a| := le_abs_self _
      _ = |z| * |a| := abs_mul _ _
      _ ≤ |z| * L := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ ≤ R*L := mul_le_mul_of_nonneg_right hz hL
  have H := mul_le_mul_of_nonneg_left (add_le_add (hprod _ _ _ _ hx Hx hlx)
    (hprod _ _ _ _ hy Hy hly)) (zero_lt_one.trans hq).le
  simp only [F,one_mul,zero_mul,sub_zero,div_one] at hder
  linarith only [hder,H]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem affineArgument_contains {c u v rx ry : ℚ} {a b : ℝ}
    (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
    (affineArgumentInterval c u v rx ry).Contains ((c:ℝ)+(u:ℝ)*a+(v:ℝ)*b) := by
  have A : |(u:ℝ)*a|≤|(u:ℝ)| * (rx:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have B : |(v:ℝ)*b|≤|(v:ℝ)| * (ry:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  obtain ⟨al,au⟩ := abs_le.mp A
  obtain ⟨bl,bu⟩ := abs_le.mp B
  simp only [affineArgumentInterval,RatInterval.Contains,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_abs]
  constructor <;> linarith only [al,au,bl,bu]

theorem affinePowerBound_sound {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℚ) (center slope : ι → RatInterval) {rx ry qUpper : ℚ}
    (hqUpper : q≤(qUpper:ℝ)) (hc : ∀ i,(center i).Contains (moment q (c i:ℝ)))
    (hj : ∀ i t, (affineArgumentInterval (c i) (u i) (v i) rx ry).Contains t →
      (slope i).Contains (signedMoment q t)) {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤
      (affinePowerBound w u v center slope rx ry qUpper:ℝ) := by
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  let pp (d : ι → ℚ) (a b : ℝ) :=
    affinePowerPartial q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i)
      (fun i => d i) a b
  have H (d : ι → ℚ) (a b : ℝ) (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
      |pp d a b|≤((RatInterval.sum fun i => (slope i).scale (w i*d i)).absUpper:ℝ) := by
    have h := RatInterval.contains_sum fun i =>
      RatInterval.contains_scale (hj i _ (affineArgument_contains ha hb)) (w i*d i)
    simpa only [pp,affinePowerPartial,Rat.cast_mul] using RatInterval.abs_le_upper h
  have hmid := RatInterval.contains_sum fun i => RatInterval.contains_scale (hc i) (w i)
  have hm : affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) 0 0≤(C.hi:ℝ) := by
    simpa only [affinePowerSum,mul_zero,add_zero] using hmid.2
  have hx₀ := (abs_nonneg _).trans hx
  have hy₀ := (abs_nonneg _).trans hy
  have hxZero : |(0:ℝ)|≤(rx:ℝ) := by simpa only [abs_zero] using hx₀
  have hyZero : |(0:ℝ)|≤(ry:ℝ) := by simpa only [abs_zero] using hy₀
  have hU : (0:ℝ)≤U.absUpper := (abs_nonneg _).trans (H u 0 0 hxZero hyZero)
  have hV : (0:ℝ)≤V.absUpper := (abs_nonneg _).trans (H v 0 0 hxZero hyZero)
  apply (affinePowerSum_le_midpoint hq _ _ _ _ hU hV hx hy (H u) (H v)).trans
  unfold affinePowerBound
  push_cast
  exact add_le_add hm (mul_le_mul_of_nonneg_right hqUpper
    (add_nonneg (mul_nonneg hx₀ hU) (mul_nonneg hy₀ hV)))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedPowerInterval_sound {t lo hi : ℚ} {b : PowerIntervalCertificate}
    (hb : b.Valid |t| lo hi) (hlo : 0<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ)) :
    (signedPowerInterval t b.values).Contains (signedMoment q (t:ℝ)) := by
  have H := PowerIntervalCertificate.sound hb hlo hl hh
  rw [signedPowerInterval,signedMoment]
  by_cases ht : 0≤t
  · have ht' : (0:ℝ)≤t := by exact_mod_cast ht
    rw [if_pos ht,if_pos ht']
    simpa only [abs_of_nonneg ht] using H
  · have ht' : ¬ (0:ℝ)≤t := by exact_mod_cast ht
    have H' : b.values.Contains ((-(t:ℝ))^(q-1)) := by
      simpa only [abs_of_neg (lt_of_not_ge ht),Rat.cast_neg] using H
    rw [if_neg ht,if_neg ht']
    simp only [RatInterval.Contains,Rat.cast_neg]
    exact ⟨neg_le_neg H'.2,neg_le_neg H'.1⟩

private theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
    {lo hi : ℚ} (hb : b.Valid c arg lo hi) (hlo : 1<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
      b.center.values.Contains (moment q (c:ℝ)) ∧
      ∀ t, arg.Contains t → (b.slopes arg).Contains (signedMoment q t) := by
  have H : b.center.values.Contains (|(c:ℝ)|^q) := by
    simpa only [Rat.cast_abs] using PowerIntervalCertificate.sound hb.1 (zero_lt_one.trans hlo) hl hh
  refine ⟨H,?_⟩
  intro t ht
  have hsub : 0<lo-1 := sub_pos.mpr hlo
  have hl' : ((lo-1:ℚ):ℝ)≤q-1 := by simpa using sub_le_sub_right hl 1
  have hh' : q-1≤((hi-1:ℚ):ℝ) := by simpa using sub_le_sub_right hh 1
  have hq : 1≤q := (show (1:ℝ)<lo by exact_mod_cast hlo).le.trans hl
  exact ⟨(signedPowerInterval_sound hb.2.1 hsub hl' hh').1.trans (signedMoment_mono hq ht.1),
    (signedMoment_mono hq ht.2).trans (signedPowerInterval_sound hb.2.2 hsub hl' hh').2⟩

theorem affinePowerSum_nonpos_of_certificate {ι : Type*} [Fintype ι] {q : ℝ}
    (w c u v : ι → ℚ) (certificate : ι → PowerRowCertificate) {rx ry lo hi : ℚ}
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (valid : ∀ i,(certificate i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)
    (total : affinePowerBound w u v (fun i => (certificate i).center.values)
      (fun i => (certificate i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)
    {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤0 := by
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have h (i : ι) := PowerRowCertificate.sound (valid i) hlo hl hh
  exact (affinePowerBound_sound hq w c u v _ _ hh (fun i => (h i).1)
    (fun i => (h i).2) hx hy).trans (by exact_mod_cast total)


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem criticalQ_bounds_of_integer_logs {lo hi : ℚ}
    (hlo₀ : (0:ℚ)≤lo) (hhi₀ : (0:ℚ)≤hi)
    (hlo : lo*(logTwo.bounds.2:ℚ)≤(logThree.bounds.1:ℚ))
    (hhi : (logThree.bounds.2:ℚ)≤hi*(logTwo.bounds.1:ℚ)) :
    (lo:ℝ)≤criticalQ ∧ criticalQ≤(hi:ℝ) := by
  have h₂ := LogWitness.sound (a:=logTwo) (x:=2) (by decide +kernel)
  have h₃ := LogWitness.sound (a:=logThree) (x:=3) (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at h₂ h₃
  have hS : (0:ℝ)<logScale := by norm_num [logScale]
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlo' : (lo:ℝ)*(logTwo.bounds.2:ℝ)≤(logThree.bounds.1:ℝ) := by
    exact_mod_cast hlo
  have hhi' : (logThree.bounds.2:ℝ)≤(hi:ℝ)*(logTwo.bounds.1:ℝ) := by
    exact_mod_cast hhi
  unfold criticalQ
  constructor
  · refine (le_div_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤lo := by exact_mod_cast hlo₀
    exact (mul_le_mul_of_nonneg_left h₂.2 hnonneg).trans
      ((by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hlo' hS.le) :
        (lo:ℝ)*((logTwo.bounds.2:ℝ)/logScale)≤
          (logThree.bounds.1:ℝ)/logScale) |>.trans h₃.1
  · refine (div_le_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤hi := by exact_mod_cast hhi₀
    exact h₃.2.trans (((by simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hhi' hS.le) :
        (logThree.bounds.2:ℝ)/logScale≤
          (hi:ℝ)*((logTwo.bounds.1:ℝ)/logScale)).trans
      (mul_le_mul_of_nonneg_left h₂.1 hnonneg))

theorem criticalQ_rational_bounds :
    ((39624/25000:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((396241/250000:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem criticalQ_tight_rational_bounds :
    ((780239/492276:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((301994/190537:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

private theorem rayPoint_zero {R : Type*} [One R] (x y : R) : rayPoint 0 x y=![1,x,y] := rfl
private theorem rayPoint_one {R : Type*} [One R] (x y : R) : rayPoint 1 x y=![x,1,y] := rfl
private theorem rayPoint_two {R : Type*} [One R] (x y : R) : rayPoint 2 x y=![x,y,1] := rfl

theorem ray_normalize (v : Fin 3 → ℝ) (h : v≠0) :
    ∃ (t : ℝ) (main : Fin 3) (x y : ℝ), |x|≤1 ∧ |y|≤1 ∧ v=t • rayPoint main x y := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hmax (k : Fin 3) : |v k|≤|v j| := hj k (Finset.mem_univ k)
  have ht : v j≠0 := by
    intro he
    apply h
    funext k
    have H := hmax k
    rw [he,abs_zero] at H
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  have hratio (k : Fin 3) : |v k/v j|≤1 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ht),one_mul]
    exact hmax k
  fin_cases j
  · refine ⟨v 0,0,v 1/v 0,v 2/v 0,hratio 1,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_zero,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 0≠0 from ht),mul_comm (v 0)]
  · refine ⟨v 1,1,v 0/v 1,v 2/v 1,hratio 0,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_one,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 1≠0 from ht),mul_comm (v 1)]
  · refine ⟨v 2,2,v 0/v 2,v 1/v 2,hratio 0,hratio 1,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_two,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 2≠0 from ht),mul_comm (v 2)]

private theorem signCenters_mul (t x y z : ℝ) (i : Fin 4) :
    signCenters (t*x) (t*y) (t*z) i = t*signCenters x y z i := by
  fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem RayBudget.scale {q : ℝ} {w : Fin 4 → ℝ} {a x : Fin 3 → ℝ} {h : ℝ}
    (H : RayBudget q w a x h) (t : ℝ) : RayBudget q w a (t • x) (t*h) := by
  have moment_mul (s : ℝ) : moment q (t*s)=|t|^q*moment q s := by
    rw [moment,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),moment]
  unfold RayBudget at H ⊢
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [signCenters_mul,← mul_sub,mul_div_assoc,moment_mul]
  have reorder (a b : ℝ) : a*(|t|^q*b)=|t|^q*(a*b) := by ring
  simp_rw [reorder,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (abs_nonneg _) _)

theorem scalarBudget_of_charts {q : ℝ} {w : Fin 4 → ℝ} {a : Fin 3 → ℝ} {cap : ℝ}
    (hq : 0<q) (ha : ∀ j,0≤a j) (hs : ∑ j,a j≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h, RayBudget q w a (rayPoint main x y) h) :
    ScalarBudget q w cap := by
  refine ⟨a,ha,hs,?_⟩
  intro v
  by_cases h : v=0
  · subst v
    refine ⟨0,?_⟩
    have hc : signCenters (0:ℝ) 0 0=0 := by
      funext i
      fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
    simp [hc,moment,Real.zero_rpow hq.ne']
  obtain ⟨t,main,x,y,hx,hy,he⟩ := ray_normalize v h
  obtain ⟨u,hu⟩ := charts main x y hx hy
  exact ⟨t*u,he.symm ▸ hu.scale t⟩

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem RatInterval.centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-(r.midpoint:ℝ)|≤(r.radius:ℝ) := by
  obtain ⟨h0,h1⟩ := hx
  rw [abs_le, RatInterval.radius, RatInterval.midpoint]
  push_cast
  constructor <;> linarith only [h0,h1]

private theorem RatInterval.half_covers {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    ∃ right, (r.half right).Contains x := by
  obtain ⟨h0,h1⟩ := hx
  rcases le_or_gt x (r.midpoint:ℝ) with h | h
  · exact ⟨false,h0,h⟩
  · exact ⟨true,h.le,h1⟩

theorem RayRectangle.half_covers {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (axis : Bool) :
    ∃ side, (r.half axis side).horizontal.Contains x ∧ (r.half axis side).vertical.Contains y := by
  cases axis
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hx
    exact ⟨side,hs,hy⟩
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hy
    exact ⟨side,hx,hs⟩


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
set_option autoImplicit false
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
set_option autoImplicit false
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
set_option autoImplicit false
theorem edge_moment_scale (q c x : ℝ) : moment q (c*x)=moment q c*moment q x := by
  unfold moment
  rw [abs_mul,Real.mul_rpow (abs_nonneg c) (abs_nonneg x)]
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
set_option autoImplicit false
local notation "qC" => criticalQ
theorem criticalQ_between_one_two : 1<qC ∧ qC<2 := by
  obtain ⟨ha,hb⟩ := criticalQ_rational_bounds
  constructor
  · exact (by norm_num : (1:ℝ)<((39624/25000:ℚ):ℝ)).trans_le ha
  · exact hb.trans_lt (by norm_num)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
set_option autoImplicit false
end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def rayLeft : Fin 3 → Fin 3 := ![1,0,0]
def rayRight : Fin 3 → Fin 3 := ![2,2,1]

def walshSign {R : Type*} [One R] [Neg R] : Fin 4 → Fin 3 → R :=
  ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]

noncomputable def walshImbalance (w : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![w 0+w 1-1/2,w 0+w 2-1/2,w 0+w 3-1/2]

private theorem walsh_vec_three_two {R : Type*} (a b c : R) :
    (![a,b,c] : Fin 3 → R) 2=c := rfl
private theorem walsh_vec_four_two {R : Type*} (a b c d : R) :
    (![a,b,c,d] : Fin 4 → R) 2=c := rfl
private theorem walsh_vec_four_three {R : Type*} (a b c d : R) :
    (![a,b,c,d] : Fin 4 → R) 3=d := rfl

theorem walshSign_abs (i : Fin 4) (j : Fin 3) : |(walshSign i j:ℝ)|=1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshSign,walsh_vec_three_two,walsh_vec_four_two,walsh_vec_four_three]

theorem walshSign_sq (i : Fin 4) (j : Fin 3) : (walshSign i j:ℝ)^2=1 := by
  rw [←sq_abs,walshSign_abs,one_pow]

theorem walshSign_products (i : Fin 4) (j : Fin 3) :
    (walshSign i (rayLeft j):ℝ)*walshSign i (rayRight j)=walshSign i j ∧
    (walshSign i j:ℝ)*walshSign i (rayLeft j)=walshSign i (rayRight j) ∧
    (walshSign i j:ℝ)*walshSign i (rayRight j)=walshSign i (rayLeft j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rayLeft,rayRight,walshSign,walsh_vec_three_two,walsh_vec_four_two,walsh_vec_four_three]

theorem walshSign_sum {w : Fin 4 → ℝ} (hW : ∑ i,w i=1) (j : Fin 3) :
    (∑ i,w i*walshSign i j)=2*walshImbalance w j := by
  rw [Fin.sum_univ_four] at hW
  rw [Fin.sum_univ_four]
  fin_cases j
  · change w 0*1+w 1*1+w 2*(-1)+w 3*(-1)=2*(w 0+w 1-1/2)
    linarith only [hW]
  · change w 0*1+w 1*(-1)+w 2*1+w 3*(-1)=2*(w 0+w 2-1/2)
    linarith only [hW]
  · change w 0*1+w 1*(-1)+w 2*(-1)+w 3*1=2*(w 0+w 3-1/2)
    linarith only [hW]

theorem walshImbalance_norm2 {w : Fin 4 → ℝ} (hW : ∑ i,w i=1) :
    (∑ j,(walshImbalance w j)^2)=∑ i,(w i-1/4)^2 := by
  rw [Fin.sum_univ_four] at hW
  simp only [Fin.sum_univ_three,Fin.sum_univ_four,walshImbalance,Matrix.cons_val_zero,
    Matrix.cons_val_one,walsh_vec_three_two]
  linear_combination (2*w 0-1/2)*hW

theorem walshImbalance_abs_le {w : Fin 4 → ℝ} {R : ℝ}
    (hW : ∑ i,w i=1) (hR : 0≤R) (hD : ∑ i,(w i-1/4)^2≤R^2) (j : Fin 3) :
    |walshImbalance w j|≤R := by
  have h := Finset.single_le_sum (s:=Finset.univ) (fun k _ => sq_nonneg (walshImbalance w k))
    (Finset.mem_univ j)
  rw [walshImbalance_norm2 hW] at h
  have H : |walshImbalance w j|^2≤R^2 := by rw [sq_abs]; exact h.trans hD
  exact (sq_le_sq₀ (abs_nonneg _) hR).mp H

theorem walshCenter_chart (i : Fin 4) (j : Fin 3) (b c : ℝ) :
    signCenters (rayPoint j b c 0) (rayPoint j b c 1) (rayPoint j b c 2) i=
      walshSign i j+walshSign i (rayLeft j)*b+walshSign i (rayRight j)*c := by
  fin_cases i <;> fin_cases j <;>
    simp [rayPoint,rayLeft,rayRight,signCenters,walshSign,walsh_vec_three_two,
      walsh_vec_four_two,walsh_vec_four_three] <;> ring

theorem walshPair_secondMoment {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (j : Fin 3) (b c : ℝ) :
    (∑ i,w i*(walshSign i (rayLeft j)*b+walshSign i (rayRight j)*c)^2)=
      b^2+c^2+4*walshImbalance w j*b*c := by
  have he (i : Fin 4) :
      (walshSign i (rayLeft j)*b+walshSign i (rayRight j)*c)^2=b^2+c^2+2*b*c*walshSign i j := by
    calc
      _ = (walshSign i (rayLeft j):ℝ)^2*b^2+(walshSign i (rayRight j):ℝ)^2*c^2+
          2*b*c*(walshSign i (rayLeft j)*walshSign i (rayRight j)) := by ring
      _ = _ := by rw [walshSign_sq,walshSign_sq,(walshSign_products i j).1,one_mul,one_mul]
  calc
    _ = ∑ i,(w i*(b^2+c^2)+(2*b*c)*(w i*walshSign i j)) := by
      exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hW,walshSign_sum hW,one_mul]
      ring


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

private def box_0 : RatInterval := ⟨(4953/3125:ℚ), (396241/250000:ℚ)⟩

private theorem bounded_0 : box_0.Contains criticalQ := RatInterval.contains_of_endpoints (show (⟨(39624/25000:ℚ), (396241/250000:ℚ)⟩ : RatInterval).Contains criticalQ from criticalQ_rational_bounds) (by decide +kernel) (by decide +kernel)

private def box_1 : RatInterval := ⟨(1:ℚ), (1:ℚ)⟩

private theorem bounded_1 : box_1.Contains (((1:ℚ)):ℝ) := RatInterval.point_contains (1:ℚ)

private def box_2 : RatInterval := ⟨(2:ℚ), (2:ℚ)⟩

private theorem bounded_2 : box_2.Contains (((2:ℚ)):ℝ) := RatInterval.point_contains (2:ℚ)

private def box_3 : RatInterval := ⟨(3:ℚ), (3:ℚ)⟩

private theorem bounded_3 : box_3.Contains (((3:ℚ)):ℝ) := RatInterval.point_contains (3:ℚ)

private def box_4 : RatInterval := ⟨(13/200:ℚ), (13/200:ℚ)⟩

private theorem bounded_4 : box_4.Contains (((13/200:ℚ)):ℝ) := RatInterval.point_contains (13/200:ℚ)

private def box_5 : RatInterval := ⟨(7/25:ℚ), (7/25:ℚ)⟩

private theorem bounded_5 : box_5.Contains (((7/25:ℚ)):ℝ) := RatInterval.point_contains (7/25:ℚ)

private def box_6 : RatInterval := ⟨(7/4:ℚ), (7/4:ℚ)⟩

private theorem bounded_6 : box_6.Contains (((7/4:ℚ)):ℝ) := RatInterval.point_contains (7/4:ℚ)

private def box_7 : RatInterval := ⟨(67/50:ℚ), (67/50:ℚ)⟩

private theorem bounded_7 : box_7.Contains (((67/50:ℚ)):ℝ) := RatInterval.point_contains (67/50:ℚ)

private def box_8 : RatInterval := ⟨(103759/250000:ℚ), (1297/3125:ℚ)⟩

private theorem bounded_8 : box_8.Contains ((((2:ℚ)):ℝ) - criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_0) (by decide +kernel) (by decide +kernel)

private def box_9 : RatInterval := ⟨(1828/3125:ℚ), (146241/250000:ℚ)⟩

private theorem bounded_9 : box_9.Contains (criticalQ - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_0 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_10 : RatInterval := ⟨(17095069098269/10000000000000:ℚ), (2136898249453/1250000000000:ℚ)⟩

private theorem bounded_10 : box_10.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_11 : RatInterval := ⟨(27095069098269/10000000000000:ℚ), (3386898249453/1250000000000:ℚ)⟩

private theorem bounded_11 : box_11.Contains ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_1 bounded_10) (by decide +kernel) (by decide +kernel)

private def box_12 : RatInterval := ⟨(1828/3125:ℚ), (146241/250000:ℚ)⟩

private theorem bounded_12 : box_12.Contains (criticalQ - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_0 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_13 : RatInterval := ⟨(91/800:ℚ), (91/800:ℚ)⟩

private theorem bounded_13 : box_13.Contains ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_6 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_14 : RatInterval := ⟨(709/800:ℚ), (709/800:ℚ)⟩

private theorem bounded_14 : box_14.Contains ((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_13) (by decide +kernel) (by decide +kernel)

private def lower_15 : PowerIntervalCertificate := ⟨⟨(9511165642871/10000000000000:ℚ), (2377792559251/2500000000000:ℚ)⟩, ⟨709, 400, -1⟩, ⟨9511165642871, 5000000000000, -1⟩, ⟨2377792559251, 1250000000000, -1⟩⟩
private def upper_15 : PowerIntervalCertificate := ⟨⟨(9511165642871/10000000000000:ℚ), (2377792559251/2500000000000:ℚ)⟩, ⟨709, 400, -1⟩, ⟨9511165642871, 5000000000000, -1⟩, ⟨2377792559251, 1250000000000, -1⟩⟩

private def box_15 : RatInterval := ⟨(9511165642871/10000000000000:ℚ), (2377792559251/2500000000000:ℚ)⟩

private theorem bounded_15 : box_15.Contains (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_15) (right:=upper_15) bounded_14 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_16 : RatInterval := ⟨(1230048428161/2000000000000:ℚ), (3075143583681/5000000000000:ℚ)⟩

private theorem bounded_16 : box_16.Contains ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_12 bounded_15 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_17 : RatInterval := ⟨(1651/3125:ℚ), (2641606666667/5000000000000:ℚ)⟩

private theorem bounded_17 : box_17.Contains (criticalQ / (((3:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_18 : RatInterval := ⟨(7/2:ℚ), (7/2:ℚ)⟩

private theorem bounded_18 : box_18.Contains ((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_6 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_19 : RatInterval := ⟨(1345365468301/1250000000000:ℚ), (2690750635721/2500000000000:ℚ)⟩

private theorem bounded_19 : box_19.Contains (((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_16 bounded_6 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_20 : RatInterval := ⟨(9417558278107/5000000000000:ℚ), (18835254450047/10000000000000:ℚ)⟩

private theorem bounded_20 : box_20.Contains ((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_19 bounded_6 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_21 : RatInterval := ⟨(9417558278107/10000000000000:ℚ), (147150425391/156250000000:ℚ)⟩

private theorem bounded_21 : box_21.Contains (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_20 bounded_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_22 : RatInterval := ⟨(399724574609/156250000000:ℚ), (25582441721893/10000000000000:ℚ)⟩

private theorem bounded_22 : box_22.Contains (((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) - (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_18 bounded_21) (by decide +kernel) (by decide +kernel)

private def box_23 : RatInterval := ⟨(540627167379/400000000000:ℚ), (2703149944087/2000000000000:ℚ)⟩

private theorem bounded_23 : box_23.Contains ((criticalQ / (((3:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) - (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_17 bounded_22 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_24 : RatInterval := ⟨(1828/3125:ℚ), (146241/250000:ℚ)⟩

private theorem bounded_24 : box_24.Contains (criticalQ - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_0 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_25 : RatInterval := ⟨(9054084/9765625:ℚ), (57946680081/62500000000:ℚ)⟩

private theorem bounded_25 : box_25.Contains (criticalQ * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_24 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_26 : RatInterval := ⟨(13/100:ℚ), (13/100:ℚ)⟩

private theorem bounded_26 : box_26.Contains ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_27 : RatInterval := ⟨(113/100:ℚ), (113/100:ℚ)⟩

private theorem bounded_27 : box_27.Contains ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_1 bounded_26) (by decide +kernel) (by decide +kernel)

private def box_28 : RatInterval := ⟨(255777873/244140625:ℚ), (2095351951729/2000000000000:ℚ)⟩

private theorem bounded_28 : box_28.Contains ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_25 bounded_27 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_29 : RatInterval := ⟨(6:ℚ), (6:ℚ)⟩

private theorem bounded_29 : box_29.Contains (((6:ℚ)):ℝ) := RatInterval.point_contains (6:ℚ)

private def box_30 : RatInterval := ⟨(91/800:ℚ), (91/800:ℚ)⟩

private theorem bounded_30 : box_30.Contains ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_6 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_31 : RatInterval := ⟨(709/800:ℚ), (709/800:ℚ)⟩

private theorem bounded_31 : box_31.Contains ((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_30) (by decide +kernel) (by decide +kernel)

private def box_32 : RatInterval := ⟨(97/160:ℚ), (97/160:ℚ)⟩

private theorem bounded_32 : box_32.Contains (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_31 bounded_5) (by decide +kernel) (by decide +kernel)

private def lower_33 : PowerIntervalCertificate := ⟨⟨(8124409082289/10000000000000:ℚ), (8124425346167/10000000000000:ℚ)⟩, ⟨97, 80, -1⟩, ⟨8124409082289, 5000000000000, -1⟩, ⟨8124425346167, 5000000000000, -1⟩⟩
private def upper_33 : PowerIntervalCertificate := ⟨⟨(8124409082289/10000000000000:ℚ), (8124425346167/10000000000000:ℚ)⟩, ⟨97, 80, -1⟩, ⟨8124409082289, 5000000000000, -1⟩, ⟨8124425346167, 5000000000000, -1⟩⟩

private def box_33 : RatInterval := ⟨(8124409082289/10000000000000:ℚ), (8124425346167/10000000000000:ℚ)⟩

private theorem bounded_33 : box_33.Contains ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_33) (right:=upper_33) bounded_32 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_34 : RatInterval := ⟨(24373227246867/5000000000000:ℚ), (24373276038501/5000000000000:ℚ)⟩

private theorem bounded_34 : box_34.Contains ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_29 bounded_33 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_35 : RatInterval := ⟨(537302703047/2500000000000:ℚ), (537308808787/2500000000000:ℚ)⟩

private theorem bounded_35 : box_35.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_28 bounded_34 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_36 : RatInterval := ⟨(3333333333333/10000000000000:ℚ), (1666666666667/5000000000000:ℚ)⟩

private theorem bounded_36 : box_36.Contains ((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_37 : RatInterval := ⟨(871/10000:ℚ), (871/10000:ℚ)⟩

private theorem bounded_37 : box_37.Contains ((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_7 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_38 : RatInterval := ⟨(11323/2000000:ℚ), (11323/2000000:ℚ)⟩

private theorem bounded_38 : box_38.Contains (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_37 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_39 : RatInterval := ⟨(3276718333333/10000000000000:ℚ), (1638359166667/5000000000000:ℚ)⟩

private theorem bounded_39 : box_39.Contains (((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_36 bounded_38) (by decide +kernel) (by decide +kernel)

private def lower_40 : PowerIntervalCertificate := ⟨⟨(2947938870957/5000000000000:ℚ), (5895907762993/10000000000000:ℚ)⟩, ⟨28, 25, -2⟩, ⟨2947938870957, 2500000000000, -1⟩, ⟨5895907762993, 5000000000000, -1⟩⟩
private def upper_40 : PowerIntervalCertificate := ⟨⟨(2947938870957/5000000000000:ℚ), (5895907762993/10000000000000:ℚ)⟩, ⟨28, 25, -2⟩, ⟨2947938870957, 2500000000000, -1⟩, ⟨5895907762993, 5000000000000, -1⟩⟩

private def box_40 : RatInterval := ⟨(2947938870957/5000000000000:ℚ), (5895907762993/10000000000000:ℚ)⟩

private theorem bounded_40 : box_40.Contains ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_40) (right:=upper_40) bounded_5 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_41 : RatInterval := ⟨(633574209513/5000000000000:ℚ), (1267169270741/10000000000000:ℚ)⟩

private theorem bounded_41 : box_41.Contains ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_35 bounded_40 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_42 : RatInterval := ⟨(31399204103/156250000000:ℚ), (502392478577/2500000000000:ℚ)⟩

private theorem bounded_42 : box_42.Contains ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_39 bounded_41) (by decide +kernel) (by decide +kernel)

private def box_43 : RatInterval := ⟨(9906/3125:ℚ), (396241/125000:ℚ)⟩

private theorem bounded_43 : box_43.Contains ((((2:ℚ)):ℝ) * criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_0 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_44 : RatInterval := ⟨(3302/3125:ℚ), (10566426666667/10000000000000:ℚ)⟩

private theorem bounded_44 : box_44.Contains (((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_43 bounded_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_45 : RatInterval := ⟨(1230048428161/1000000000000:ℚ), (3075143583681/2500000000000:ℚ)⟩

private theorem bounded_45 : box_45.Contains ((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_16 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_46 : RatInterval := ⟨(21525847492817/10000000000000:ℚ), (21526005085767/10000000000000:ℚ)⟩

private theorem bounded_46 : box_46.Contains (((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_45 bounded_6 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_47 : RatInterval := ⟨(1399180087033/10000000000000:ℚ), (55967613223/400000000000:ℚ)⟩

private theorem bounded_47 : box_47.Contains ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_46 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_48 : RatInterval := ⟨(11399180087033/10000000000000:ℚ), (455967613223/400000000000:ℚ)⟩

private theorem bounded_48 : box_48.Contains ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_1 bounded_47) (by decide +kernel) (by decide +kernel)

private def box_49 : RatInterval := ⟨(6022414823581/5000000000000:ℚ), (12044870868741/10000000000000:ℚ)⟩

private theorem bounded_49 : box_49.Contains ((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_44 bounded_48 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_50 : RatInterval := ⟨(1261858313501/2000000000000:ℚ), (630930749041/1000000000000:ℚ)⟩

private theorem bounded_50 : box_50.Contains ((((1:ℚ)):ℝ) / criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_51 : RatInterval := ⟨(369069250959/1000000000000:ℚ), (738141686499/2000000000000:ℚ)⟩

private theorem bounded_51 : box_51.Contains ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_50) (by decide +kernel) (by decide +kernel)

private def box_52 : RatInterval := ⟨(369069250959/500000000000:ℚ), (738141686499/1000000000000:ℚ)⟩

private theorem bounded_52 : box_52.Contains ((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_51 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_53 : RatInterval := ⟨(88785/32768:ℚ), (44393/16384:ℚ)⟩

private theorem bounded_53 : box_53.Contains ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints bounded_11 (by decide +kernel) (by decide +kernel)

private def lower_54 : PowerIntervalCertificate := ⟨⟨(16555017732439/10000000000000:ℚ), (3311022345783/2000000000000:ℚ)⟩, ⟨6022414823581, 5000000000000, 0⟩, ⟨16555017732439, 10000000000000, 0⟩, ⟨3311022345783, 2000000000000, 0⟩⟩
private def upper_54 : PowerIntervalCertificate := ⟨⟨(16555171245223/10000000000000:ℚ), (16555265244299/10000000000000:ℚ)⟩, ⟨12044870868741, 10000000000000, 0⟩, ⟨16555171245223, 10000000000000, 0⟩, ⟨16555265244299, 10000000000000, 0⟩⟩

private def box_54 : RatInterval := ⟨(16555017732439/10000000000000:ℚ), (16555265244299/10000000000000:ℚ)⟩

private theorem bounded_54 : box_54.Contains (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_rpow_of_certificates (left:=lower_54) (right:=upper_54) bounded_49 bounded_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_55 : RatInterval := ⟨(1527486998531/1250000000000:ℚ), (6110065703933/5000000000000:ℚ)⟩

private theorem bounded_55 : box_55.Contains (((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_52 bounded_54 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_56 : RatInterval := ⟨(7095069098269/10000000000000:ℚ), (886898249453/1250000000000:ℚ)⟩

private theorem bounded_56 : box_56.Contains (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_11 bounded_2) (by decide +kernel) (by decide +kernel)

private def box_57 : RatInterval := ⟨(23249/32768:ℚ), (11625/16384:ℚ)⟩

private theorem bounded_57 : box_57.Contains (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints bounded_56 (by decide +kernel) (by decide +kernel)

private def lower_58 : PowerIntervalCertificate := ⟨⟨(359469494209/2500000000000:ℚ), (1437997923543/10000000000000:ℚ)⟩, ⟨26, 25, -4⟩, ⟨359469494209, 312500000000, -3⟩, ⟨1437997923543, 1250000000000, -3⟩⟩
private def upper_58 : PowerIntervalCertificate := ⟨⟨(359469494209/2500000000000:ℚ), (1437997923543/10000000000000:ℚ)⟩, ⟨26, 25, -4⟩, ⟨359469494209, 312500000000, -3⟩, ⟨1437997923543, 1250000000000, -3⟩⟩

private def box_58 : RatInterval := ⟨(359469494209/2500000000000:ℚ), (1437997923543/10000000000000:ℚ)⟩

private theorem bounded_58 : box_58.Contains ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_58) (right:=upper_58) bounded_4 bounded_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_59 : RatInterval := ⟨(219633991509/1250000000000:ℚ), (878626179497/5000000000000:ℚ)⟩

private theorem bounded_59 : box_59.Contains ((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) * ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_55 bounded_58 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_60 : RatInterval := ⟨(637010976449/2000000000000:ℚ), (1592547984831/5000000000000:ℚ)⟩

private theorem bounded_60 : box_60.Contains (criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_42 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_61 : RatInterval := ⟨(17095069098269/10000000000000:ℚ), (2136898249453/1250000000000:ℚ)⟩

private theorem bounded_61 : box_61.Contains (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_11 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_62 : RatInterval := ⟨(56017/32768:ℚ), (28009/16384:ℚ)⟩

private theorem bounded_62 : box_62.Contains (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints bounded_61 (by decide +kernel) (by decide +kernel)

private def lower_63 : PowerIntervalCertificate := ⟨⟨(1414365435023/10000000000000:ℚ), (707207409679/5000000000000:ℚ)⟩, ⟨637010976449, 500000000000, -2⟩, ⟨1414365435023, 1250000000000, -3⟩, ⟨707207409679, 625000000000, -3⟩⟩
private def upper_63 : PowerIntervalCertificate := ⟨⟨(11049973643/78125000000:ℚ), (1414446011171/10000000000000:ℚ)⟩, ⟨1592547984831, 1250000000000, -2⟩, ⟨11049973643, 9765625000, -3⟩, ⟨1414446011171, 1250000000000, -3⟩⟩

private def box_63 : RatInterval := ⟨(1414365435023/10000000000000:ℚ), (1414446011171/10000000000000:ℚ)⟩

private theorem bounded_63 : box_63.Contains ((criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_63) (right:=upper_63) bounded_60 bounded_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_64 : RatInterval := ⟨(6211166485659/5000000000000:ℚ), (12424316343431/10000000000000:ℚ)⟩

private theorem bounded_64 : box_64.Contains (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) * ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)))) / ((criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_59 bounded_63 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_65 : RatInterval := ⟨(4627167379/400000000000:ℚ), (23149944087/2000000000000:ℚ)⟩

private theorem bounded_65 : box_65.Contains (((criticalQ / (((3:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) - (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ)))) - (((67/50:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_23 bounded_7) (by decide +kernel) (by decide +kernel)

private def box_66 : RatInterval := ⟨(975683656569/10000000000000:ℚ), (488833514341/5000000000000:ℚ)⟩

private theorem bounded_66 : box_66.Contains ((((67/50:ℚ)):ℝ) - (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) * ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)))) / ((criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_7 bounded_64) (by decide +kernel) (by decide +kernel)

theorem uniform_numeric_axis : 0<(((criticalQ / (((3:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) - (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ)))) - (((67/50:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_65.lo:ℝ) := by norm_num [box_65]
  exact h.trans_le bounded_65.1

theorem uniform_numeric_floor : 0<((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_42.lo:ℝ) := by norm_num [box_42]
  exact h.trans_le bounded_42.1

theorem uniform_numeric_penalty : 0<((((67/50:ℚ)):ℝ) - (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) * ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)))) / ((criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ))))) := by
  have h : (0:ℝ)<(box_66.lo:ℝ) := by norm_num [box_66]
  exact h.trans_le bounded_66.1


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1500000

local notation "qC" => criticalQ
local notation "uniformR" => (13/200:ℝ)
local notation "uniformK" => (7/4:ℝ)
local notation "uniformA" => (67/50:ℝ)

theorem criticalQ_two_power : (2:ℝ)^qC=3 := by
  have h := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  rw [Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),criticalQ,
    show Real.log 2*(Real.log 3/Real.log 2)=Real.log 3 by field_simp [h],
    Real.exp_log (show (0:ℝ)<3 by norm_num)]

theorem critical_scale_half (x : ℝ) : moment qC (x/2)=moment qC x/3 := by
  unfold moment
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),Real.div_rpow (abs_nonneg x) (by norm_num),
    criticalQ_two_power]

theorem uniform_axis_bound {w : Fin 4 → ℝ} (hW : ∑ i,w i=1) (hw : ∀ i,0≤w i)
    (hD : ∑ i,(w i-1/4)^2≤uniformR^2) (j : Fin 3) :
    (∑ i,w i*moment qC ((walshSign i j-uniformK*walshImbalance w j)/2))≤
      1/3-uniformA*(walshImbalance w j)^2 := by
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  let η := walshImbalance w j
  let h := uniformK*η
  let B := (1:ℝ)-uniformK*uniformR
  let C := qC*(qC-1)/2*B^(qC-2)
  have hB : 0<B := by norm_num [B]
  have hη : |η|≤uniformR := walshImbalance_abs_le hW (by norm_num) hD j
  have hh : |h|≤uniformK*uniformR := by
    dsimp [h]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<uniformK)]
    exact mul_le_mul_of_nonneg_left hη (by norm_num)
  have hOne : moment qC 1=1 := by simp [moment]
  have hJ : signedMoment qC 1=1 := by simp [signedMoment]
  have point (i : Fin 4) :
      moment qC ((walshSign i j-h)/2)≤(1-qC*(walshSign i j)*h+C*h^2)/3 := by
    let s : ℝ := walshSign i j
    have hS : |s|=1 := walshSign_abs i j
    have hS₂ : s^2=1 := walshSign_sq i j
    have hs : s*h≤uniformK*uniformR := by
      have H := le_abs_self (s*h)
      rw [abs_mul,hS,one_mul] at H
      exact H.trans hh
    have hSide : B≤1+ -(s*h) := by dsimp [B]; linarith only [hs]
    have HH := moment_taylor_upper_smooth hq hq₂.le hB
      (Or.inl ⟨show B≤(1:ℝ) by norm_num [B],hSide⟩)
    rw [hOne,hJ,mul_one,neg_sq,mul_pow,hS₂,one_mul] at HH
    have he : s-h=s*(1+ -(s*h)) := by nlinarith only [hS₂,congrArg (fun t : ℝ => h*t) hS₂]
    change moment qC ((s-h)/2)≤(1-qC*s*h+C*h^2)/3
    change moment qC (1+ -(s*h))≤1+qC* -(s*h)+C*h^2 at HH
    rw [critical_scale_half,he,edge_moment_scale,moment,hS,Real.one_rpow,one_mul]
    exact div_le_div_of_nonneg_right (by nlinarith only [HH]) (by norm_num)
  calc
    _ ≤ ∑ i,w i*((1-qC*(walshSign i j)*h+C*h^2)/3) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i)
    _ = (1-2*qC*η*h+C*h^2)/3 := by
      calc
        _ = ∑ i,((w i*(1+C*h^2))-(qC*h)*(w i*walshSign i j))/3 := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,hW,
            walshSign_sum hW,one_mul]
          change _ = (1-2*qC*η*h+C*h^2)/3
          ring
    _ ≤ _ := by
      have H := uniform_numeric_axis
      push_cast at H
      have hp : B^(qC-2)=1/B^(2-qC) := by
        rw [show qC-2= -(2-qC) by ring,Real.rpow_neg hB.le,one_div]
      have E : (1-2*qC*η*h+C*h^2)/3=
          1/3-(qC/3*(2*uniformK-(qC-1)/B^(2-qC)*uniformK*uniformK/2))*η^2 := by
        dsimp only [h,C]
        rw [hp]
        ring
      rw [E]
      have HH : uniformA≤qC/3*(2*uniformK-(qC-1)/B^(2-qC)*uniformK*uniformK/2) := by
        dsimp [B]
        linarith only [H]
      nlinarith only [mul_le_mul_of_nonneg_right HH (sq_nonneg η)]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "qC" => criticalQ
local notation "uR" => (13/200:ℝ)
local notation "uK" => (7/4:ℝ)
local notation "uA" => (67/50:ℝ)
local notation "uS" => (7/25:ℝ)

noncomputable def uniformP : ℝ := 1+1/(qC-1)
noncomputable def uniformAxisCurvature : ℝ := (qC-1)/(1-uK*uR)^(2-qC)
noncomputable def uniformTailCurvature : ℝ :=
  qC*(qC-1)*(1+2*uR)/(6*(1-uK*uR-uS)^(2-qC))
noncomputable def uniformFloor : ℝ :=
  1/3-uA*uR*uR-uniformTailCurvature*uS^(2-qC)
noncomputable def uniformGradient (r s : ℝ) : ℝ :=
  (2*qC/3)*((1+uniformAxisCurvature*uK*uR)*|r|+uniformAxisCurvature*uK*uR*|s|)
noncomputable def uniformPenalty (g : ℝ) : ℝ :=
  (1-1/qC)*g^uniformP/(qC*uniformFloor)^(uniformP-1)

noncomputable def uniformCoefficients (w : Fin 4 → ℝ) (j : Fin 3) : ℝ :=
  let η := walshImbalance w
  1/3-uA*(η j)^2+
    uniformPenalty (uniformGradient (η (rayRight j)) (η (rayLeft j)))+
    uniformPenalty (uniformGradient (η (rayLeft j)) (η (rayRight j)))

theorem uniform_qp_conjugate : Real.HolderConjugate qC uniformP := by
  have hq := criticalQ_between_one_two.1
  have H := Real.HolderConjugate.conjExponent hq
  have E : Real.conjExponent qC=uniformP := by
    unfold Real.conjExponent uniformP
    field_simp [sub_ne_zero.mpr hq.ne'] <;> ring
  rwa [E] at H

theorem uniformP_gt_two : 2<uniformP := by
  have hq := criticalQ_between_one_two
  unfold uniformP
  have H : 1<1/(qC-1) := (lt_div_iff₀ (sub_pos.mpr hq.1)).mpr (by linarith only [hq.2])
  linarith only [H]

theorem uniformAxisCurvature_nonneg : 0≤uniformAxisCurvature := by
  unfold uniformAxisCurvature
  exact div_nonneg (sub_nonneg.mpr criticalQ_between_one_two.1.le)
    (Real.rpow_nonneg (by norm_num) _)

theorem uniformTailCurvature_nonneg : 0≤uniformTailCurvature := by
  have hq := criticalQ_between_one_two.1
  unfold uniformTailCurvature
  exact div_nonneg (mul_nonneg (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le)) (by norm_num))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))

theorem uniformFloor_positive : 0<uniformFloor := by
  unfold uniformFloor uniformTailCurvature
  simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using uniform_numeric_floor

theorem uniformGradient_nonneg (r s : ℝ) : 0≤uniformGradient r s := by
  unfold uniformGradient
  have hc := uniformAxisCurvature_nonneg
  have hq := criticalQ_between_one_two.1
  positivity

theorem uniformPenalty_nonneg {g : ℝ} (hg : 0≤g) : 0≤uniformPenalty g := by
  unfold uniformPenalty
  have hq := criticalQ_between_one_two.1
  have hq₀ := zero_lt_one.trans hq
  have h := sub_nonneg.mpr ((div_le_one hq₀).mpr hq.le)
  exact div_nonneg (mul_nonneg h (Real.rpow_nonneg hg _))
    (Real.rpow_nonneg (mul_nonneg hq₀.le uniformFloor_positive.le) _)

theorem uniform_weighted_young {g v : ℝ} (hg : 0≤g) (hv : 0≤v) :
    g*v≤uniformFloor*v^qC+uniformPenalty g := by
  let m := uniformFloor
  let p := uniformP
  let c := qC*m
  have hc : 0<c := mul_pos (zero_lt_one.trans criticalQ_between_one_two.1) uniformFloor_positive
  have hpq := uniform_qp_conjugate
  have hroot := Real.rpow_pos_of_pos hc (1/qC)
  have powq : (c^(1/qC))^qC=c := by
    rw [←Real.rpow_mul hc.le,div_mul_cancel₀ _ hpq.ne_zero,Real.rpow_one]
  have p_div_q : p/qC=p-1 := by
    have H := hpq.inv_add_inv_eq_one
    have hh := congrArg (fun t : ℝ => p*t) H
    have pp : p*(1/p)=1 := mul_one_div_cancel hpq.symm.ne_zero
    change p*(qC⁻¹+p⁻¹)=p*1 at hh
    rw [mul_one,mul_add,show p*p⁻¹=1 by simpa only [one_div] using pp] at hh
    rw [div_eq_mul_inv]
    linarith only [hh]
  have powp : (c^(1/qC))^p=c^(p-1) := by
    rw [←Real.rpow_mul hc.le,show 1/qC*p=p/qC by ring,p_div_q]
  have left : (c^(1/qC)*v)^qC/qC=m*v^qC := by
    rw [Real.mul_rpow hroot.le hv,powq]
    dsimp [c]
    field_simp [hpq.ne_zero]
  have right : (g/c^(1/qC))^p/p=uniformPenalty g := by
    rw [Real.div_rpow hg hroot.le,powp]
    have coef : 1/p=1-1/qC := by
      have H := hpq.inv_add_inv_eq_one
      simpa only [one_div,eq_sub_iff_add_eq,add_comm] using H
    unfold uniformPenalty
    change _=(1-1/qC)*g^p/c^(p-1)
    rw [←coef]
    ring
  have H := Real.young_inequality_of_nonneg (mul_nonneg hroot.le hv) (div_nonneg hg hroot.le) hpq
  change (c^(1/qC)*v)*(g/c^(1/qC))≤(c^(1/qC)*v)^qC/qC+(g/c^(1/qC))^p/p at H
  rw [left,right] at H
  have eq : (c^(1/qC)*v)*(g/c^(1/qC))=g*v := by field_simp [hroot.ne'] <;> ring
  rwa [eq] at H

theorem uniform_coefficients_floor (w : Fin 4 → ℝ) (j : Fin 3) :
    1/3-uA*(walshImbalance w j)^2≤uniformCoefficients w j := by
  unfold uniformCoefficients
  have hL := uniformPenalty_nonneg (uniformGradient_nonneg
    (walshImbalance w (rayRight j)) (walshImbalance w (rayLeft j)))
  have hR := uniformPenalty_nonneg (uniformGradient_nonneg
    (walshImbalance w (rayLeft j)) (walshImbalance w (rayRight j)))
  linarith only [hL,hR]

theorem uniform_coefficients_ge_tail
    {w : Fin 4 → ℝ} (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤uR^2)
    (j : Fin 3) : uniformFloor+uniformTailCurvature*uS^(2-qC)≤uniformCoefficients w j := by
  have H := walshImbalance_abs_le hW (by norm_num) hD j
  have H' : (walshImbalance w j)^2≤uR^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  have J := mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℝ)≤uA)
  have K := uniform_coefficients_floor w j
  unfold uniformFloor
  linarith only [J,K]

noncomputable def uniformGradientMass : ℝ :=
  (2*qC/3)*(1+2*uniformAxisCurvature*uK*uR)

noncomputable def uniformPenaltyFactor : ℝ :=
  (1-1/qC)/(qC*uniformFloor)^(uniformP-1)

private theorem uniformPenalty_eq_factor (g : ℝ) :
    uniformPenalty g=uniformPenaltyFactor*g^uniformP := by
  unfold uniformPenalty uniformPenaltyFactor
  ring

private theorem uniformPenaltyFactor_nonneg : 0≤uniformPenaltyFactor := by
  rw [←mul_one uniformPenaltyFactor,←Real.one_rpow uniformP,←uniformPenalty_eq_factor]
  exact uniformPenalty_nonneg zero_le_one

private theorem uniformGradientMass_nonneg : 0≤uniformGradientMass := by
  unfold uniformGradientMass
  have hc := uniformAxisCurvature_nonneg
  have hq := criticalQ_between_one_two.1
  positivity

private theorem uniform_pair_penalty (x y : ℝ) :
    uniformPenalty (uniformGradient x y)+uniformPenalty (uniformGradient y x)≤
      uniformPenaltyFactor*uniformGradientMass^uniformP*(|x|^uniformP+|y|^uniformP) := by
  let s := uniformAxisCurvature*uK*uR
  let A := (1+s)/(1+2*s)
  let B := s/(1+2*s)
  have hs : 0≤s := mul_nonneg (mul_nonneg uniformAxisCurvature_nonneg (by norm_num)) (by norm_num)
  have hs' : 0<1+2*s := by linarith only [hs]
  have ha : 0≤A := div_nonneg (by linarith only [hs]) hs'.le
  have hb : 0≤B := div_nonneg hs hs'.le
  have hsum : A+B=1 := by dsimp [A,B]; field_simp [hs'.ne'] <;> ring
  have e (u v : ℝ) : uniformGradient u v=uniformGradientMass*(A * |u| + B * |v|) := by
    have H : uniformGradientMass=(2*qC/3)*(1+2*s) := by
      unfold uniformGradientMass
      dsimp [s]
      ring
    rw [H]
    unfold uniformGradient
    change (2*qC/3)*((1+s) * |u| + s * |v|) = _
    dsimp only [A,B]
    field_simp [hs'.ne'] <;> ring
  have hp : 1≤uniformP := (by norm_num : (1:ℝ)≤2).trans uniformP_gt_two.le
  have convex_power (u v : ℝ) :
      (A * |u| + B * |v|)^uniformP≤A*|u|^uniformP+B*|v|^uniformP := by
    have hu := abs_nonneg u
    have hv := abs_nonneg v
    have H := (moment_convex hp).2 (mem_univ |u|) (mem_univ |v|) ha hb hsum
    simpa only [smul_eq_mul,moment,abs_abs,abs_of_nonneg (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))]
      using H
  simp only [uniformPenalty_eq_factor,e,
    Real.mul_rpow uniformGradientMass_nonneg (add_nonneg (mul_nonneg ha (abs_nonneg _))
      (mul_nonneg hb (abs_nonneg _)))]
  have H := add_le_add (convex_power x y) (convex_power y x)
  have U : A*|x|^uniformP+B*|y|^uniformP+(A*|y|^uniformP+B*|x|^uniformP)=
      |x|^uniformP+|y|^uniformP := by
    calc
      _ = (A+B)*(|x|^uniformP+|y|^uniformP) := by ring
      _ = _ := by rw [hsum,one_mul]
  rw [U] at H
  have G := mul_le_mul_of_nonneg_left H (mul_nonneg uniformPenaltyFactor_nonneg
    (Real.rpow_nonneg uniformGradientMass_nonneg uniformP))
  nlinarith only [G]

private theorem uniform_imbalance_power {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) (j : Fin 3) :
    |walshImbalance w j|^uniformP≤uR^(uniformP-2)*(walshImbalance w j)^2 := by
  let x := walshImbalance w j
  have h := walshImbalance_abs_le hW (by norm_num) hD j
  have hp := uniformP_gt_two
  by_cases h0 : x=0
  · change |x|^uniformP≤uR^(uniformP-2)*x^2
    simp [h0,Real.zero_rpow (lt_trans (by norm_num : (0:ℝ)<2) hp).ne']
  · have hbase : 0 < |x| := abs_pos.mpr h0
    have hq : |x|^uniformP=|x|^(uniformP-2)*x^2 := by
      calc
        _ = |x|^(uniformP-2)*|x|^((2:ℕ):ℝ) := by rw [←Real.rpow_add hbase]; congr 1; push_cast; ring
        _ = _ := by rw [Real.rpow_natCast,sq_abs]
    change |x|^uniformP≤uR^(uniformP-2)*x^2
    rw [hq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase.le h (sub_nonneg.mpr hp.le))
      (sq_nonneg _)

theorem uniform_coefficients_sum {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) : (∑ j,uniformCoefficients w j)≤1 := by
  let η := walshImbalance w
  let P := fun i j => uniformPenalty (uniformGradient (η i) (η j))
  let A := uniformPenaltyFactor*uniformGradientMass^uniformP
  have hA : 0≤A := mul_nonneg uniformPenaltyFactor_nonneg (Real.rpow_nonneg uniformGradientMass_nonneg _)
  have hGain : 2*A*uR^(uniformP-2)≤uA := by
    have H := uniform_numeric_penalty
    push_cast at H
    have V : 2*(1-1/qC)*uniformGradientMass^uniformP*uR^(uniformP-2)/
        (qC*uniformFloor)^(uniformP-1)≤uA := (sub_pos.mp H).le
    calc
      _ = 2*(1-1/qC)*uniformGradientMass^uniformP*uR^(uniformP-2)/
          (qC*uniformFloor)^(uniformP-1) := by dsimp [A,uniformPenaltyFactor]; ring
      _ ≤ _ := V
  have p01 : P 0 1+P 1 0≤A*(|η 0|^uniformP+|η 1|^uniformP) := uniform_pair_penalty _ _
  have p02 : P 0 2+P 2 0≤A*(|η 0|^uniformP+|η 2|^uniformP) := uniform_pair_penalty _ _
  have p12 : P 1 2+P 2 1≤A*(|η 1|^uniformP+|η 2|^uniformP) := uniform_pair_penalty _ _
  have hp (j : Fin 3) : |η j|^uniformP≤uR^(uniformP-2)*(η j)^2 :=
    uniform_imbalance_power hW hD j
  have H := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hp 0) (hp 1)) (hp 2))
    (mul_nonneg (by norm_num : (0:ℝ)≤2) hA)
  have G := mul_le_mul_of_nonneg_right hGain (add_nonneg (add_nonneg
    (sq_nonneg (η 0)) (sq_nonneg (η 1))) (sq_nonneg (η 2)))
  rw [Fin.sum_univ_three]
  change (1/3-uA*(η 0)^2+P 2 1+P 1 2)+
    (1/3-uA*(η 1)^2+P 2 0+P 0 2)+(1/3-uA*(η 2)^2+P 1 0+P 0 1)≤1
  nlinarith only [p01,p02,p12,H,G]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1750000

local notation "qC" => criticalQ
local notation "uR" => (13/200:ℝ)
local notation "uK" => (7/4:ℝ)

private theorem uniform_axis_root_shift {z : ℝ} (hz : |z|≤uK*uR) :
    |(1+z)^(qC-1)-1|≤uniformAxisCurvature*|z| := by
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  let B := (1:ℝ)-uK*uR
  have hB : 0<B := by norm_num [B]
  have h1 : B≤1 := by norm_num [B]
  have hz' : B≤1+z := by
    dsimp only [B]
    linarith only [(abs_le.mp hz).1]
  have H := signedMoment_lipschitz_separated hq hq₂.le hB (Or.inl ⟨h1,hz'⟩)
  simp only [signedMoment,if_pos (hB.le.trans hz'),if_pos zero_le_one,Real.one_rpow,add_sub_cancel_left] at H
  have eq : (qC-1)*B^(qC-2)=uniformAxisCurvature := by
    rw [show qC-2= -(2-qC) by ring,Real.rpow_neg hB.le,←div_eq_mul_inv]
    rfl
  exact H.trans_eq (by rw [eq])

theorem uniform_chart_gradient {w : Fin 4 → ℝ}
    (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤uR^2)
    (j k l : Fin 3) (hSign : ∀ i,(walshSign i k:ℝ)*walshSign i j=walshSign i l) :
    |(qC/3)*(∑ i,w i*walshSign i k*signedMoment qC (walshSign i j-uK*walshImbalance w j))|≤
      uniformGradient (walshImbalance w l) (walshImbalance w k) := by
  let η := walshImbalance w
  let h := uK*η j
  let R := qC-1
  let f := (1-h)^R
  let g := (1+h)^R
  let A := (f+g)/2
  let B := (f-g)/2
  let E := uniformAxisCurvature*uK*uR
  have hη : |η j|≤uR := walshImbalance_abs_le hW (by norm_num) hD j
  have hh : |h|≤uK*uR := by
    dsimp only [h]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<uK)]
    exact mul_le_mul_of_nonneg_left hη (by norm_num)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hh
  have hc := uniformAxisCurvature_nonneg
  have ef : |f-1|≤E := by
    have H := uniform_axis_root_shift (z:= -h) (by simpa only [abs_neg] using hh)
    have G := mul_le_mul_of_nonneg_left hh hc
    simp only [abs_neg,←sub_eq_add_neg] at H
    exact H.trans (by dsimp [E]; linarith only [G])
  have eg : |g-1|≤E := by
    have H := (uniform_axis_root_shift hh).trans (mul_le_mul_of_nonneg_left hh hc)
    exact H.trans_eq (by dsimp [E]; ring)
  have hA₀ : 0≤A := div_nonneg
    (add_nonneg (Real.rpow_nonneg (by linarith only [hhi]) _) (Real.rpow_nonneg (by linarith only [hlo]) _))
    (by norm_num)
  have hA : |A|≤1+E := by
    rw [abs_of_nonneg hA₀]
    have H := (le_abs_self (f-1)).trans ef
    have G := (le_abs_self (g-1)).trans eg
    dsimp only [A]
    linarith only [H,G]
  have hB : |B|≤E := by
    have H : f-g=(f-1)-(g-1) := by ring
    unfold B
    rw [H,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have J := (abs_sub (f-1) (g-1)).trans (add_le_add ef eg)
    linarith only [J]
  have form (i : Fin 4) : signedMoment qC (walshSign i j-h)=walshSign i j*A+B := by
    have hs : (walshSign i j:ℝ)=1 ∨ (walshSign i j:ℝ)= -1 :=
      abs_eq_abs.mp (by rw [walshSign_abs,abs_one])
    rcases hs with he | he
    · rw [he,signedMoment,if_pos (by linarith only [hhi] : 0≤1-h)]
      dsimp [A,B,f,g,R]
      ring
    · rw [he,signedMoment,if_neg (by linarith only [hlo] : ¬(0:ℝ)≤ -1-h),
        show -(-1-h)=1+h by ring]
      dsimp [A,B,f,g,R]
      ring
  have H : (∑ i,w i*walshSign i k*signedMoment qC (walshSign i j-h))=
      2*A*η l+2*B*η k := by
    calc
      _ = ∑ i,(A*(w i*walshSign i l)+B*(w i*walshSign i k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [form]
        calc
          _ = A*w i*(walshSign i k*walshSign i j)+B*(w i*walshSign i k) := by ring
          _ = _ := by rw [hSign]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,walshSign_sum hW l,walshSign_sum hW k]
        change _=2*A*η l+2*B*η k
        ring
  have hq : 0≤qC/3 := div_nonneg (zero_lt_one.trans criticalQ_between_one_two.1).le (by norm_num)
  change |(qC/3)*(∑ i,w i*walshSign i k*signedMoment qC (walshSign i j-h))|≤_
  rw [H,abs_mul,abs_of_nonneg hq]
  have bound : |2*A*η l+2*B*η k|≤2*(1+E) * |η l| + 2*E * |η k| := by
    calc
      _ ≤ 2 * |A| * |η l| + 2 * |B| * |η k| := by
        simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] using
          abs_add_le (2*A*η l) (2*B*η k)
      _ ≤ 2*(1+E) * |η l| + 2*E * |η k| :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (abs_nonneg _))
  calc
    _ ≤ (qC/3)*(2*(1+E) * |η l| + 2*E * |η k|) := mul_le_mul_of_nonneg_left bound hq
    _ = _ := by
      unfold uniformGradient
      dsimp [E,η]
      ring


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2200000

local notation "qC" => criticalQ
local notation "uR" => (13/200:ℝ)
local notation "uK" => (7/4:ℝ)
local notation "uS" => (7/25:ℝ)

theorem uniform_tail_square {v : ℝ} (hv : |v|≤uS) :
    v^2≤uS^(2-qC)*moment qC v := by
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  calc
    _ = |v|^((2-qC)+qC) := by
      rw [show (2-qC)+qC=(2:ℝ) by ring, show (2:ℝ)=(2:ℕ) by norm_num,
        Real.rpow_natCast,sq_abs]
    _ = |v|^(2-qC)*moment qC v := by
      rw [Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hq₂.le)
        (zero_lt_one.trans hq).le, moment]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) hv (sub_nonneg.mpr hq₂.le))
      (Real.rpow_nonneg (abs_nonneg _) _)

theorem uniform_chart_taylor {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hw : ∀ i,0≤w i) (hD : ∑ i,(w i-1/4)^2≤uR^2)
    (j : Fin 3) (b c : ℝ) (hTail : |b|+|c|≤uS) :
    let h := uK*walshImbalance w j
    let x := fun i : Fin 4 => walshSign i j-h
    (∑ i,w i*moment qC ((signCenters (rayPoint j b c 0) (rayPoint j b c 1)
      (rayPoint j b c 2) i-h)/2))≤
    (∑ i,w i*moment qC (x i/2))+
      (qC/3)*(∑ i,w i*walshSign i (rayLeft j)*signedMoment qC (x i))*b+
      (qC/3)*(∑ i,w i*walshSign i (rayRight j)*signedMoment qC (x i))*c+
      uniformTailCurvature*(b^2+c^2) := by
  dsimp only
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  let h := uK*walshImbalance w j
  let x := fun i : Fin 4 => (walshSign i j:ℝ)-h
  let d := fun i : Fin 4 => (walshSign i (rayLeft j):ℝ)*b+walshSign i (rayRight j)*c
  let D := (1:ℝ)-uK*uR-uS
  let C := qC*(qC-1)/6*D^(qC-2)
  have hD₀ : 0<D := by norm_num [D]
  have hC : 0≤C := mul_nonneg (div_nonneg
    (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le)) (by norm_num))
    (Real.rpow_nonneg hD₀.le _)
  have hη := walshImbalance_abs_le hW (by norm_num : (0:ℝ)≤uR) hD j
  have hh : |h|≤uK*uR := by
    dsimp only [h]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<uK)]
    exact mul_le_mul_of_nonneg_left hη (by norm_num)
  have hd (i : Fin 4) : |d i|≤uS := by
    dsimp only [d]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,walshSign_abs,walshSign_abs,one_mul,one_mul]
    exact hTail
  have point (i : Fin 4) : moment qC ((x i+d i)/2)≤
      moment qC (x i/2)+(qC/3)*signedMoment qC (x i)*d i+C*(d i)^2 := by
    have hSep : (D≤x i ∧ D≤x i+d i) ∨ (x i≤ -D ∧ x i+d i≤ -D) := by
      have hs : (walshSign i j:ℝ)=1 ∨ (walshSign i j:ℝ)= -1 :=
        abs_eq_abs.mp (by rw [walshSign_abs,abs_one])
      obtain ⟨hlo,hhi⟩ := abs_le.mp hh
      obtain ⟨dlo,dhi⟩ := abs_le.mp (hd i)
      dsimp only [x,D]
      rcases hs with hs | hs
      · rw [hs]
        left
        constructor <;> linarith only [hhi,dlo]
      · rw [hs]
        right
        constructor <;> linarith only [hlo,dhi]
    have T := moment_taylor_upper_smooth hq hq₂.le hD₀ hSep
    rw [critical_scale_half,critical_scale_half]
    dsimp only [C]
    linarith only [T]
  have second : (∑ i,w i*(d i)^2)≤(1+2*uR)*(b^2+c^2) := by
    dsimp only [d]
    rw [walshPair_secondMoment hW]
    have T : walshImbalance w j*b*c≤uR*(|b| * |c|) := by
      calc
        _ ≤ |walshImbalance w j*b*c| := le_abs_self _
        _ = |walshImbalance w j| * (|b| * |c|) := by rw [abs_mul,abs_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hη (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have V := sq_nonneg (|b|-|c|)
    have E₁ := sq_abs b
    have E₂ := sq_abs c
    nlinarith only [T,V,E₁,E₂]
  have curvature : C*(1+2*uR)=uniformTailCurvature := by
    unfold uniformTailCurvature
    dsimp only [C,D]
    rw [show qC-2= -(2-qC) by ring,Real.rpow_neg hD₀.le]
    ring
  change (∑ i,w i*moment qC ((signCenters (rayPoint j b c 0) (rayPoint j b c 1)
    (rayPoint j b c 2) i-h)/2))≤_
  calc
    _ = ∑ i,w i*moment qC ((x i+d i)/2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [walshCenter_chart]
      congr 2
      dsimp [x,d]
      ring
    _ ≤ ∑ i,w i*(moment qC (x i/2)+(qC/3)*signedMoment qC (x i)*d i+C*(d i)^2) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i))
    _ = (∑ i,w i*moment qC (x i/2))+
        (qC/3)*(∑ i,w i*walshSign i (rayLeft j)*signedMoment qC (x i))*b+
        (qC/3)*(∑ i,w i*walshSign i (rayRight j)*signedMoment qC (x i))*c+
        C*(∑ i,w i*(d i)^2) := by
      calc
        _ = ∑ i,(w i*moment qC (x i/2)+
          (qC/3*(w i*walshSign i (rayLeft j)*signedMoment qC (x i)))*b+
          (qC/3*(w i*walshSign i (rayRight j)*signedMoment qC (x i)))*c+
          C*(w i*(d i)^2)) := by
          apply Finset.sum_congr rfl
          intro i _
          conv_lhs => rw [show d i=(walshSign i (rayLeft j):ℝ)*b+walshSign i (rayRight j)*c from rfl]
          dsimp only [d]
          ring
        _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left second hC
      rw [←mul_assoc,curvature] at H
      linarith only [H]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000

def uniformRadius : ℚ := 13/200
def uniformAxisGain : ℚ := 67/50
def uniformTailSplit : ℚ := 7/25

structure PowerRangeWitness where
  lower : PowerIntervalCertificate
  upper : PowerIntervalCertificate

def PowerRangeWitness.result (data : PowerRangeWitness) : RatInterval :=
  ⟨data.lower.values.lo,data.upper.values.hi⟩

def PowerRangeWitness.Valid (data : PowerRangeWitness) (base exponent : RatInterval) : Prop :=
  0≤base.lo ∧ data.lower.Valid base.lo exponent.lo exponent.hi ∧
    data.upper.Valid base.hi exponent.lo exponent.hi

instance (data : PowerRangeWitness) (base exponent : RatInterval) : Decidable (data.Valid base exponent) := by
  unfold PowerRangeWitness.Valid
  infer_instance

theorem PowerRangeWitness.sound {data : PowerRangeWitness} {base exponent : RatInterval} {x q : ℝ}
    (H : data.Valid base exponent) (hE : 0<exponent.lo) (hx : base.Contains x) (hq : exponent.Contains q) :
    data.result.Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq H.1 hE H.2.1 H.2.2

def farRectRoot : RayRectangle := ⟨⟨0,1⟩,⟨0,1⟩⟩
def farExponent : RatInterval := ⟨39624/25000,396241/250000⟩

def farInputs (r : RayRectangle) : Fin (2+4) → RatInterval :=
  let A := RatInterval.point 1
  let B := RatInterval.point (-1)
  let x := r.horizontal
  let y := r.vertical
  Fin.addCases ![x,y]
    ![((A.add x).add y).absolute,((A.sub x).sub y).absolute,
      ((B.add x).sub y).absolute,((B.sub x).add y).absolute]

noncomputable def farValues (x y : ℝ) : Fin (2+4) → ℝ :=
  Fin.addCases ![x,y] ![|1+x+y|,|1-x-y|,|-1+x-y|,|-1-x+y|]

theorem farInputs_sound {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (i : Fin (2+4)) :
    (farInputs r i).Contains (farValues x y i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · exact hx
    · exact hy
  · have hp : (RatInterval.point 1).Contains (1:ℝ) := by
      norm_num [RatInterval.point,RatInterval.Contains]
    have hn : (RatInterval.point (-1)).Contains (-1:ℝ) := by
      norm_num [RatInterval.point,RatInterval.Contains]
    fin_cases j
    · exact RatInterval.contains_absolute (RatInterval.contains_add (RatInterval.contains_add hp hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_sub (RatInterval.contains_sub hp hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_sub (RatInterval.contains_add hn hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_add (RatInterval.contains_sub hn hx) hy)

def farMomentsBound (data : Fin (2+4) → PowerRangeWitness) (i : Fin 4) : RatInterval :=
  ((data (Fin.natAdd 2 i)).result).scale (1/3)

noncomputable def farMoments (q x y : ℝ) (i : Fin 4) : ℝ :=
  (farValues x y (Fin.natAdd 2 i))^q/3

def farSlackBound (data : Fin (2+4) → PowerRangeWitness) : RatInterval :=
  (((((RatInterval.point 1).add (data 0).result).add (data 1).result).scale (1/3)).sub
    ((RatInterval.sum (farMomentsBound data)).scale (1/4))).sub
    (RatInterval.point (uniformAxisGain*uniformRadius^2))

noncomputable def farSlack (q x y : ℝ) : ℝ :=
  (1+x^q+y^q)/3-(∑ i,farMoments q x y i)/4-
      ((uniformAxisGain:ℝ)*(uniformRadius:ℝ)^2)

def allPairs {R : Type*} [Add R] (f : Fin 4 → Fin 4 → R) : R :=
  f 0 1+f 0 2+f 0 3+f 1 2+f 1 3+f 2 3

def farVarianceUpper (data : Fin (2+4) → PowerRangeWitness) : ℚ :=
  (allPairs fun i j => ((farMomentsBound data i).sub (farMomentsBound data j)).absUpper^2)/4

noncomputable def farVariance (q x y : ℝ) : ℝ :=
  (allPairs fun i j => (farMoments q x y i-farMoments q x y j)^2)/4

def FarRectValid (r : RayRectangle) (data : Fin (2+4) → PowerRangeWitness) : Prop :=
  (∀ i,(data i).Valid (farInputs r i) farExponent) ∧
    0≤(farSlackBound data).lo ∧
    uniformRadius^2*farVarianceUpper data≤(farSlackBound data).lo^2

instance (r : RayRectangle) (data : Fin (2+4) → PowerRangeWitness) : Decidable (FarRectValid r data) := by
  unfold FarRectValid
  infer_instance

theorem farRect_sound {r : RayRectangle} {data : Fin (2+4) → PowerRangeWitness} {x y : ℝ}
    (H : FarRectValid r data) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have hpow (i : Fin (2+4)) : (data i).result.Contains ((farValues x y i)^criticalQ) :=
    PowerRangeWitness.sound (H.1 i) (by norm_num [farExponent]) (farInputs_sound hx hy i)
      criticalQ_rational_bounds
  have hM (i : Fin 4) : (farMomentsBound data i).Contains (farMoments criticalQ x y i) := by
    have hm := RatInterval.contains_scale (hpow (Fin.natAdd 2 i)) (1/3)
    convert hm using 1 <;> first | rfl | simp only [farMoments,one_div,Rat.cast_div,Rat.cast_one] <;> ring
  have hh (i j : Fin 4) :
      (farMoments criticalQ x y i-farMoments criticalQ x y j)^2≤
        (((farMomentsBound data i).sub (farMomentsBound data j)).absUpper:ℝ)^2 := by
    have H := RatInterval.abs_le_upper (RatInterval.contains_sub (hM i) (hM j))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  have hv : farVariance criticalQ x y≤(farVarianceUpper data:ℝ) := by
    unfold farVariance farVarianceUpper
    simp only [allPairs,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_pow]
    exact div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (hh 0 1) (hh 0 2)) (hh 0 3)) (hh 1 2)) (hh 1 3)) (hh 2 3)) (by norm_num)
  have hxP : (data 0).result.Contains (x^criticalQ) := hpow 0
  have hyP : (data 1).result.Contains (y^criticalQ) := hpow 1
  have hS := RatInterval.contains_sub
    (RatInterval.contains_sub (RatInterval.contains_scale
      (RatInterval.contains_add (RatInterval.contains_add (RatInterval.point_contains 1) hxP) hyP) (1/3))
      (RatInterval.contains_scale (RatInterval.contains_sum hM) (1/4)))
    (RatInterval.point_contains (uniformAxisGain*uniformRadius^2))
  have hBound : (farSlackBound data).Contains (farSlack criticalQ x y) := by
    convert hS using 1 <;> first | rfl |
      simp only [farSlack,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] <;> ring
  have hs : (0:ℝ)≤(farSlackBound data).lo := by exact_mod_cast H.2.1
  have hv' : (uniformRadius:ℝ)^2*(farVarianceUpper data:ℝ)≤((farSlackBound data).lo:ℝ)^2 := by
    exact_mod_cast H.2.2
  exact ⟨hs.trans hBound.1,(mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    (hv'.trans (pow_le_pow_left₀ hs hBound.1 2))⟩

inductive UniformFarTree where
  | excluded
  | leaf (data : Fin (2+4) → PowerRangeWitness)
  | split (axis : Bool) (first last : UniformFarTree)

def UniformFarTree.Valid (r : RayRectangle) : UniformFarTree → Prop
  | .excluded => r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit
  | .leaf data => FarRectValid r data
  | .split axis first last => first.Valid (r.half axis false) ∧ last.Valid (r.half axis true)

instance UniformFarTree.validDecidable (r : RayRectangle) (tree : UniformFarTree) :
    Decidable (tree.Valid r) :=
  match tree with
  | .excluded => inferInstanceAs
      (Decidable (r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit))
  | .leaf data => inferInstanceAs (Decidable (FarRectValid r data))
  | .split axis first last =>
    @instDecidableAnd _ _ (UniformFarTree.validDecidable (r.half axis false) first)
      (UniformFarTree.validDecidable (r.half axis true) last)

theorem UniformFarTree.sound {tree : UniformFarTree} {r : RayRectangle} {x y : ℝ}
    (H : tree.Valid r) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  induction tree generalizing r with
  | excluded =>
    have h : r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit := H
    rcases h with h | h
    · have J : (r.horizontal.hi:ℝ)<r.vertical.lo := by exact_mod_cast h
      exact False.elim ((hx.2.trans_lt J).not_ge (hy.1.trans hOrder))
    · have J : (r.horizontal.hi:ℝ)+(r.vertical.hi:ℝ)<uniformTailSplit := by exact_mod_cast h
      exact False.elim (((add_le_add hx.2 hy.2).trans_lt J).not_ge hTail)
  | leaf data => exact farRect_sound H hx hy
  | split axis first last left right =>
    obtain ⟨side,Hx,Hy⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 Hx Hy
    · exact right H.2 Hx Hy


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem uniformFar_weighted {w : Fin 4 → ℝ} {x y : ℝ}
    (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤(uniformRadius:ℝ)^2)
    (hFar : 0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2) :
    (∑ i,w i*farMoments criticalQ x y i)≤
      (1+x^criticalQ+y^criticalQ)/3-(uniformAxisGain:ℝ)*(uniformRadius:ℝ)^2 := by
  let m := farMoments criticalQ x y
  let μ : ℝ := (∑ i,m i)/4
  let f := fun i => w i-1/4
  let g := fun i => m i-μ
  have hV : (∑ i,(g i)^2)=farVariance criticalQ x y := by
    unfold farVariance allPairs
    change (∑ i,(m i-μ)^2)=_
    simp only [Fin.sum_univ_four,μ]
    change _=((m 0-m 1)^2+(m 0-m 2)^2+(m 0-m 3)^2+
      (m 1-m 2)^2+(m 1-m 3)^2+(m 2-m 3)^2)/4
    ring
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hNN : 0≤farVariance criticalQ x y := by
    rw [←hV]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (g i)
  have H' : (∑ i,f i*g i)^2≤(farSlack criticalQ x y)^2 :=
    H.trans (by rw [hV]; exact (mul_le_mul_of_nonneg_right hD hNN).trans hFar.2)
  have hT : ∑ i,f i*g i≤farSlack criticalQ x y := by
    have h : |∑ i,f i*g i|≤farSlack criticalQ x y :=
      (sq_le_sq₀ (abs_nonneg _) hFar.1).mp (by rw [sq_abs]; exact H')
    exact (le_abs_self _).trans h
  have eq : (∑ i,f i*g i)=(∑ i,w i*m i)-μ := by
    rw [Fin.sum_univ_four] at hW
    simp only [f,g,μ,Fin.sum_univ_four]
    linear_combination -((m 0+m 1+m 2+m 3)/4)*hW
  rw [eq] at hT
  change _≤_
  dsimp only [m,μ] at hT
  unfold farSlack at hT
  linarith only [hT]

theorem uniform_budget_floor {q : ℝ} {w : Fin 4 → ℝ} {a x : Fin 3 → ℝ}
    (hq : 0<q) (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤(uniformRadius:ℝ)^2)
    (ha : ∀ j,(1:ℝ)/3-(uniformAxisGain:ℝ)*(walshImbalance w j)^2≤a j)
    (hx : ∀ j,|x j|≤1) :
    (∑ j,moment q (x j))/3-(uniformAxisGain:ℝ)*(uniformRadius:ℝ)^2≤
      ∑ j,a j*moment q (x j) := by
  have hA : (0:ℝ)≤uniformAxisGain := by norm_num [uniformAxisGain]
  have hP (j : Fin 3) : 0≤moment q (x j) := Real.rpow_nonneg (abs_nonneg _) _
  have hP₁ (j : Fin 3) : moment q (x j)≤1 := by
    unfold moment
    exact (Real.rpow_le_rpow (abs_nonneg _) (hx j) hq.le).trans_eq (Real.one_rpow _)
  have h (j : Fin 3) :
      moment q (x j)/3-(uniformAxisGain:ℝ)*(walshImbalance w j)^2≤a j*moment q (x j) := by
    have M := mul_le_mul_of_nonneg_right (ha j) (hP j)
    have H := mul_le_of_le_one_right (mul_nonneg hA (sq_nonneg (walshImbalance w j))) (hP₁ j)
    nlinarith only [M,H]
  have J := Finset.sum_le_sum (s:=Finset.univ) fun j _ => h j
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,walshImbalance_norm2 hW] at J
  have K := mul_le_mul_of_nonneg_left hD hA
  linarith only [J,K]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem farMoments_formula (q x y : ℝ) (i : Fin 4) :
    farMoments q x y i=|signCenters (1:ℝ) x y i|^q/3 := by
  fin_cases i <;> rfl

private def chartRows (j : Fin 3) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,2,1,3],![0,2,3,1]] j

private def chartRowsInv (j : Fin 3) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,2,1,3],![0,3,1,2]] j

private def chartRowPerm (j : Fin 3) : Fin 4 ≃ Fin 4 where
  toFun := chartRows j
  invFun := chartRowsInv j
  left_inv i := by fin_cases j <;> fin_cases i <;> rfl
  right_inv i := by fin_cases j <;> fin_cases i <;> rfl

private theorem orient_vec_three_two {R : Type*} (a b c : R) :
    (![a,b,c] : Fin 3 → R) 2=c := rfl
private theorem orient_vec_four_two {R : Type*} (a b c d : R) :
    (![a,b,c,d] : Fin 4 → R) 2=c := rfl
private theorem orient_vec_four_three {R : Type*} (a b c d : R) :
    (![a,b,c,d] : Fin 4 → R) 3=d := rfl

private theorem chart_farMoments (j : Fin 3) (x y : ℝ) (i : Fin 4) :
    moment criticalQ ((signCenters (rayPoint j x y 0) (rayPoint j x y 1)
      (rayPoint j x y 2) i)/2)=farMoments criticalQ x y (chartRowPerm j i) := by
  rw [critical_scale_half,farMoments_formula,moment]
  apply congrArg (fun t : ℝ => t^criticalQ/3)
  apply abs_eq_abs.mpr
  fin_cases j <;> fin_cases i <;>
    norm_num [rayPoint,signCenters,chartRowPerm,chartRows,Matrix.vecHead,Matrix.vecTail,
      orient_vec_three_two,orient_vec_four_two,orient_vec_four_three] <;>
    first | left; ring | right; ring

private theorem farMoments_flip_left (q x y : ℝ) (i : Fin 4) :
    farMoments q (-x) y i=farMoments q x y (walshEquiv 2 i) := by
  rw [farMoments_formula,farMoments_formula]
  apply congrArg (fun t : ℝ => t^q/3)
  apply abs_eq_abs.mpr
  fin_cases i
  · right; change 1+ -x+y= -(-1+x-y); ring
  · right; change 1- -x-y= -(-1-x+y); ring
  · right; change -1+ -x-y= -(1+x+y); ring
  · right; change -1- -x+y= -(1-x-y); ring

private theorem farMoments_flip_right (q x y : ℝ) (i : Fin 4) :
    farMoments q x (-y) i=farMoments q x y (walshEquiv 3 i) := by
  rw [farMoments_formula,farMoments_formula]
  apply congrArg (fun t : ℝ => t^q/3)
  apply abs_eq_abs.mpr
  fin_cases i
  · right; change 1+x+ -y= -(-1-x+y); ring
  · right; change 1-x- -y= -(-1+x-y); ring
  · right; change -1+x- -y= -(1-x-y); ring
  · right; change -1-x+ -y= -(1+x+y); ring

private theorem farMoments_swap (q x y : ℝ) (i : Fin 4) :
    farMoments q y x i=farMoments q x y (Equiv.swap 2 3 i) := by
  rw [farMoments_formula,farMoments_formula]
  apply congrArg (fun t : ℝ => t^q/3)
  apply abs_eq_abs.mpr
  fin_cases i
  · left; change 1+y+x=1+x+y; ring
  · left; change 1-y-x=1-x-y; ring
  · left; change -1+y-x= -1-x+y; ring
  · left; change -1-y+x= -1+x-y; ring

private theorem farMoments_abs (q x y : ℝ) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i,farMoments q x y i=farMoments q |x| |y| (e i) := by
  have left : ∃ e : Fin 4 ≃ Fin 4, ∀ i,farMoments q x y i=farMoments q |x| y (e i) := by
    rcases le_total 0 x with h | h
    · exact ⟨Equiv.refl _,fun i => by simp only [abs_of_nonneg h,Equiv.refl_apply]⟩
    · refine ⟨walshEquiv 2,fun i =>?_⟩
      rw [abs_of_nonpos h,←farMoments_flip_left,neg_neg]
  have right : ∃ e : Fin 4 ≃ Fin 4, ∀ i,farMoments q |x| y i=farMoments q |x| |y| (e i) := by
    rcases le_total 0 y with h | h
    · exact ⟨Equiv.refl _,fun i => by simp only [abs_of_nonneg h,Equiv.refl_apply]⟩
    · refine ⟨walshEquiv 3,fun i =>?_⟩
      rw [abs_of_nonpos h,←farMoments_flip_right,neg_neg]
  obtain ⟨e,he⟩ := left
  obtain ⟨f,hf⟩ := right
  exact ⟨e.trans f,fun i => (he i).trans (hf (e i))⟩

theorem chart_farMoment_orientation (j : Fin 3) (x y : ℝ) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i,
      moment criticalQ ((signCenters (rayPoint j x y 0) (rayPoint j x y 1) (rayPoint j x y 2) i)/2)=
      farMoments criticalQ (max |x| |y|) (min |x| |y|) (e i) := by
  obtain ⟨e,he⟩ := farMoments_abs criticalQ x y
  rcases le_total |y| |x| with h | h
  · rw [max_eq_left h,min_eq_right h]
    exact ⟨(chartRowPerm j).trans e,fun i => (chart_farMoments j x y i).trans (he _)⟩
  · rw [max_eq_right h,min_eq_left h]
    exact ⟨((chartRowPerm j).trans e).trans (Equiv.swap 2 3),fun i =>
      (chart_farMoments j x y i).trans ((he _).trans (farMoments_swap criticalQ |y| |x| _))⟩

open scoped BigOperators

theorem uniform_far_chart {w : Fin 4 → ℝ} {a : Fin 3 → ℝ}
    (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤(uniformRadius:ℝ)^2)
    (ha : ∀ j,(1:ℝ)/3-(uniformAxisGain:ℝ)*(walshImbalance w j)^2≤a j)
    (cert : ∀ {b c : ℝ}, 0≤b → b≤1 → 0≤c → c≤1 → c≤b →
      (uniformTailSplit:ℝ)≤b+c →
      0≤farSlack criticalQ b c ∧
        (uniformRadius:ℝ)^2*farVariance criticalQ b c≤(farSlack criticalQ b c)^2)
    (j : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1)
    (hTail : (uniformTailSplit:ℝ)≤|x|+|y|) :
    RayBudget criticalQ w a (rayPoint j x y) 0 := by
  let b := max |x| |y|
  let c := min |x| |y|
  let v := rayPoint j x y
  have hq := zero_lt_one.trans criticalQ_between_one_two.1
  have hxy : b+c=|x|+|y| := by
    rcases le_total |x| |y| with h | h <;>
      simp only [b,c,max_eq_left,max_eq_right,min_eq_left,min_eq_right,h,add_comm]
  obtain ⟨e,he⟩ := chart_farMoment_orientation j x y
  let W := fun i => w (e.symm i)
  have hWSum : ∑i,W i=1 := (e.symm.sum_comp w).trans hW
  have hWD : ∑i,(W i-1/4)^2≤(uniformRadius:ℝ)^2 :=
    (e.symm.sum_comp (fun i => (w i-1/4)^2)).trans_le hD
  have H := uniformFar_weighted hWSum hWD (cert
    ((abs_nonneg x).trans (le_max_left _ _)) (max_le hx hy)
    (le_min (abs_nonneg _) (abs_nonneg _)) ((min_le_left _ _).trans hx)
    ((min_le_left _ _).trans (le_max_left _ _)) (by rw [hxy]; exact hTail))
  have Eq : (∑ i,w i*moment criticalQ ((signCenters (v 0) (v 1) (v 2) i)/2))=
      ∑ i,W i*farMoments criticalQ b c i := by
    calc
      _ = ∑ i,w i*farMoments criticalQ b c (e i) :=
        Finset.sum_congr rfl (fun i _ => congrArg (fun t => w i*t) (he i))
      _ = _ := by simpa only [W,Equiv.symm_apply_apply] using
        e.sum_comp (fun i => W i*farMoments criticalQ b c i)
  have hv (i : Fin 3) : |v i|≤1 := by
    fin_cases j <;> fin_cases i <;>
      first | exact hx | exact hy | change |(1:ℝ)|≤1; norm_num
  have hFloor := uniform_budget_floor hq hW hD ha hv
  have sum_moments : (∑ i,moment criticalQ (v i))=1+b^criticalQ+c^criticalQ := by
    have sv : (∑ i,moment criticalQ (v i))=1+|x|^criticalQ+|y|^criticalQ := by
      rw [Fin.sum_univ_three]
      fin_cases j <;>
        simp [v,rayPoint,moment,orient_vec_three_two] <;>
        ring
    rw [sv]
    rcases le_total |x| |y| with h | h <;>
      simp only [b,c,max_eq_left,max_eq_right,min_eq_left,min_eq_right,h] <;> ring
  rw [sum_moments] at hFloor
  unfold RayBudget
  simp only [sub_zero]
  exact Eq.trans_le (H.trans hFloor)


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 18000000

private def far_node_100000000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(10466414282049/5000000000000:ℚ), (20932867590443/10000000000000:ℚ)⟩, ⟨51, 32, 0⟩, ⟨10466414282049, 10000000000000, 1⟩, ⟨20932867590443, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(599641372977/2500000000000:ℚ), (2398574134309/10000000000000:ℚ)⟩, ⟨13, 8, -2⟩, ⟨599641372977, 312500000000, -3⟩, ⟨2398574134309, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_100000000_valid : far_node_100000000.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true false).half false false) := by decide +kernel

private def far_node_100000001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(18391015536393/10000000000000:ℚ), (2298880476913/1250000000000:ℚ)⟩, ⟨47, 32, 0⟩, ⟨18391015536393, 10000000000000, 0⟩, ⟨2298880476913, 1250000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_100000001_valid : far_node_100000001.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true false).half false true) := by decide +kernel

private def far_node_10000000 : UniformFarTree := .split false far_node_100000000 far_node_100000001

private theorem far_node_10000000_valid : far_node_10000000.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true false) := ⟨far_node_100000000_valid, far_node_100000001_valid⟩

private def far_node_100000010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(4449751604301/2000000000000:ℚ), (5562200731133/2500000000000:ℚ)⟩, ⟨53, 32, 0⟩, ⟨4449751604301, 4000000000000, 1⟩, ⟨5562200731133, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(368121668059/2000000000000:ℚ), (92030810111/500000000000:ℚ)⟩, ⟨11, 8, -2⟩, ⟨368121668059, 250000000000, -3⟩, ⟨92030810111, 62500000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(18391015536393/10000000000000:ℚ), (2298880476913/1250000000000:ℚ)⟩, ⟨47, 32, 0⟩, ⟨18391015536393, 10000000000000, 0⟩, ⟨2298880476913, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_100000010_valid : far_node_100000010.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true true).half false false) := by decide +kernel

private def far_node_100000011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(10466414282049/5000000000000:ℚ), (20932867590443/10000000000000:ℚ)⟩, ⟨51, 32, 0⟩, ⟨10466414282049, 10000000000000, 1⟩, ⟨20932867590443, 20000000000000, 1⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(599641372977/2500000000000:ℚ), (2398574134309/10000000000000:ℚ)⟩, ⟨13, 8, -2⟩, ⟨599641372977, 312500000000, -3⟩, ⟨2398574134309, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(2145770198003/1250000000000:ℚ), (8583092496823/5000000000000:ℚ)⟩, ⟨45, 32, 0⟩, ⟨2145770198003, 1250000000000, 0⟩, ⟨8583092496823, 5000000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_100000011_valid : far_node_100000011.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true true).half false true) := by decide +kernel

private def far_node_10000001 : UniformFarTree := .split false far_node_100000010 far_node_100000011

private theorem far_node_10000001_valid : far_node_10000001.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true true) := ⟨far_node_100000010_valid, far_node_100000011_valid⟩

private def far_node_1000000 : UniformFarTree := .split true far_node_10000000 far_node_10000001

private theorem far_node_1000000_valid : far_node_1000000.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false) := ⟨far_node_10000000_valid, far_node_10000001_valid⟩

private def far_node_100000100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(4449751604301/2000000000000:ℚ), (5562200731133/2500000000000:ℚ)⟩, ⟨53, 32, 0⟩, ⟨4449751604301, 4000000000000, 1⟩, ⟨5562200731133, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(368121668059/2000000000000:ℚ), (92030810111/500000000000:ℚ)⟩, ⟨11, 8, -2⟩, ⟨368121668059, 250000000000, -3⟩, ⟨92030810111, 62500000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(599641372977/2500000000000:ℚ), (2398574134309/10000000000000:ℚ)⟩, ⟨13, 8, -2⟩, ⟨599641372977, 312500000000, -3⟩, ⟨2398574134309, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(10466414282049/5000000000000:ℚ), (20932867590443/10000000000000:ℚ)⟩, ⟨51, 32, 0⟩, ⟨10466414282049, 10000000000000, 1⟩, ⟨20932867590443, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_100000100_valid : far_node_100000100.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true false).half false false) := by decide +kernel

private def far_node_100000101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(10466414282049/5000000000000:ℚ), (20932867590443/10000000000000:ℚ)⟩, ⟨51, 32, 0⟩, ⟨10466414282049, 10000000000000, 1⟩, ⟨20932867590443, 20000000000000, 1⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(599641372977/2500000000000:ℚ), (2398574134309/10000000000000:ℚ)⟩, ⟨13, 8, -2⟩, ⟨599641372977, 312500000000, -3⟩, ⟨2398574134309, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_100000101_valid : far_node_100000101.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true false).half false true) := by decide +kernel

private def far_node_10000010 : UniformFarTree := .split false far_node_100000100 far_node_100000101

private theorem far_node_10000010_valid : far_node_10000010.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true false) := ⟨far_node_100000100_valid, far_node_100000101_valid⟩

private def far_node_100000110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(23594063216407/10000000000000:ℚ), (5898528582597/2500000000000:ℚ)⟩, ⟨55, 32, 0⟩, ⟨23594063216407, 20000000000000, 1⟩, ⟨5898528582597, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(83697312251/625000000000:ℚ), (66958189549/500000000000:ℚ)⟩, ⟨9, 8, -2⟩, ⟨83697312251, 78125000000, -3⟩, ⟨66958189549, 62500000000, -3⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_100000110_valid : far_node_100000110.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true true).half false false) := by decide +kernel

private def far_node_100000111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(4449751604301/2000000000000:ℚ), (5562200731133/2500000000000:ℚ)⟩, ⟨53, 32, 0⟩, ⟨4449751604301, 4000000000000, 1⟩, ⟨5562200731133, 5000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(368121668059/2000000000000:ℚ), (92030810111/500000000000:ℚ)⟩, ⟨11, 8, -2⟩, ⟨368121668059, 250000000000, -3⟩, ⟨92030810111, 62500000000, -3⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(18391015536393/10000000000000:ℚ), (2298880476913/1250000000000:ℚ)⟩, ⟨47, 32, 0⟩, ⟨18391015536393, 10000000000000, 0⟩, ⟨2298880476913, 1250000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_100000111_valid : far_node_100000111.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true true).half false true) := by decide +kernel

private def far_node_10000011 : UniformFarTree := .split false far_node_100000110 far_node_100000111

private theorem far_node_10000011_valid : far_node_10000011.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true true) := ⟨far_node_100000110_valid, far_node_100000111_valid⟩

private def far_node_1000001 : UniformFarTree := .split true far_node_10000010 far_node_10000011

private theorem far_node_1000001_valid : far_node_1000001.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true) := ⟨far_node_10000010_valid, far_node_10000011_valid⟩

private def far_node_100000 : UniformFarTree := .split false far_node_1000000 far_node_1000001

private theorem far_node_100000_valid : far_node_100000.Valid (((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false) := ⟨far_node_1000000_valid, far_node_1000001_valid⟩

private def far_node_100001000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(23594063216407/10000000000000:ℚ), (5898528582597/2500000000000:ℚ)⟩, ⟨55, 32, 0⟩, ⟨23594063216407, 20000000000000, 1⟩, ⟨5898528582597, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(83697312251/625000000000:ℚ), (66958189549/500000000000:ℚ)⟩, ⟨9, 8, -2⟩, ⟨83697312251, 78125000000, -3⟩, ⟨66958189549, 62500000000, -3⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(2145770198003/1250000000000:ℚ), (8583092496823/5000000000000:ℚ)⟩, ⟨45, 32, 0⟩, ⟨2145770198003, 1250000000000, 0⟩, ⟨8583092496823, 5000000000000, 0⟩⟩⟩
]

private theorem far_node_100001000_valid : far_node_100001000.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false).half true false).half false false) := by decide +kernel

private def far_node_100001001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(4449751604301/2000000000000:ℚ), (5562200731133/2500000000000:ℚ)⟩, ⟨53, 32, 0⟩, ⟨4449751604301, 4000000000000, 1⟩, ⟨5562200731133, 5000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(368121668059/2000000000000:ℚ), (92030810111/500000000000:ℚ)⟩, ⟨11, 8, -2⟩, ⟨368121668059, 250000000000, -3⟩, ⟨92030810111, 62500000000, -3⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(2564669791229/5000000000000:ℚ), (320584264041/625000000000:ℚ)⟩, ⟨21, 16, -1⟩, ⟨2564669791229, 2500000000000, -1⟩, ⟨320584264041, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(15972748507963/10000000000000:ℚ), (15972767385479/10000000000000:ℚ)⟩, ⟨43, 32, 0⟩, ⟨15972748507963, 10000000000000, 0⟩, ⟨15972767385479, 10000000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_100001001_valid : far_node_100001001.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false).half true false).half false true) := by decide +kernel

private def far_node_10000100 : UniformFarTree := .split false far_node_100001000 far_node_100001001

private theorem far_node_10000100_valid : far_node_10000100.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false).half true false) := ⟨far_node_100001000_valid, far_node_100001001_valid⟩

private def far_node_10000101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_10000101_valid : far_node_10000101.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false).half true true) := by decide +kernel

private def far_node_1000010 : UniformFarTree := .split true far_node_10000100 far_node_10000101

private theorem far_node_1000010_valid : far_node_1000010.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false) := ⟨far_node_10000100_valid, far_node_10000101_valid⟩

private def far_node_10000110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_10000110_valid : far_node_10000110.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false true).half true false) := by decide +kernel

private def far_node_10000111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_10000111_valid : far_node_10000111.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false true).half true true) := by decide +kernel

private def far_node_1000011 : UniformFarTree := .split true far_node_10000110 far_node_10000111

private theorem far_node_1000011_valid : far_node_1000011.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false true) := ⟨far_node_10000110_valid, far_node_10000111_valid⟩

private def far_node_100001 : UniformFarTree := .split false far_node_1000010 far_node_1000011

private theorem far_node_100001_valid : far_node_100001.Valid (((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true) := ⟨far_node_1000010_valid, far_node_1000011_valid⟩

private def far_node_10000 : UniformFarTree := .split true far_node_100000 far_node_100001

private theorem far_node_10000_valid : far_node_10000.Valid ((((((farRectRoot).half false true).half true false).half false false).half true false).half false false) := ⟨far_node_100000_valid, far_node_100001_valid⟩

private def far_node_10001000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩
]

private theorem far_node_10001000_valid : far_node_10001000.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false false).half true false) := by decide +kernel

private def far_node_10001001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_10001001_valid : far_node_10001001.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false false).half true true) := by decide +kernel

private def far_node_1000100 : UniformFarTree := .split true far_node_10001000 far_node_10001001

private theorem far_node_1000100_valid : far_node_1000100.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false false) := ⟨far_node_10001000_valid, far_node_10001001_valid⟩

private def far_node_10001010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩
]

private theorem far_node_10001010_valid : far_node_10001010.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false true).half true false) := by decide +kernel

private def far_node_10001011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩
]

private theorem far_node_10001011_valid : far_node_10001011.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false true).half true true) := by decide +kernel

private def far_node_1000101 : UniformFarTree := .split true far_node_10001010 far_node_10001011

private theorem far_node_1000101_valid : far_node_1000101.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false true) := ⟨far_node_10001010_valid, far_node_10001011_valid⟩

private def far_node_100010 : UniformFarTree := .split false far_node_1000100 far_node_1000101

private theorem far_node_100010_valid : far_node_100010.Valid (((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false) := ⟨far_node_1000100_valid, far_node_1000101_valid⟩

private def far_node_10001100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_10001100_valid : far_node_10001100.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false false).half true false) := by decide +kernel

private def far_node_10001101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_10001101_valid : far_node_10001101.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false false).half true true) := by decide +kernel

private def far_node_1000110 : UniformFarTree := .split true far_node_10001100 far_node_10001101

private theorem far_node_1000110_valid : far_node_1000110.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false false) := ⟨far_node_10001100_valid, far_node_10001101_valid⟩

private def far_node_10001110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_10001110_valid : far_node_10001110.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false true).half true false) := by decide +kernel

private def far_node_10001111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_10001111_valid : far_node_10001111.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false true).half true true) := by decide +kernel

private def far_node_1000111 : UniformFarTree := .split true far_node_10001110 far_node_10001111

private theorem far_node_1000111_valid : far_node_1000111.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false true) := ⟨far_node_10001110_valid, far_node_10001111_valid⟩

private def far_node_100011 : UniformFarTree := .split false far_node_1000110 far_node_1000111

private theorem far_node_100011_valid : far_node_100011.Valid (((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true) := ⟨far_node_1000110_valid, far_node_1000111_valid⟩

private def far_node_10001 : UniformFarTree := .split true far_node_100010 far_node_100011

private theorem far_node_10001_valid : far_node_10001.Valid ((((((farRectRoot).half false true).half true false).half false false).half true false).half false true) := ⟨far_node_100010_valid, far_node_100011_valid⟩

private def far_node_1000 : UniformFarTree := .split false far_node_10000 far_node_10001

private theorem far_node_1000_valid : far_node_1000.Valid (((((farRectRoot).half false true).half true false).half false false).half true false) := ⟨far_node_10000_valid, far_node_10001_valid⟩

private def far_node_10010000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_10010000_valid : far_node_10010000.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false false).half true false) := by decide +kernel

private def far_node_10010001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_10010001_valid : far_node_10010001.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false false).half true true) := by decide +kernel

private def far_node_1001000 : UniformFarTree := .split true far_node_10010000 far_node_10010001

private theorem far_node_1001000_valid : far_node_1001000.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false false) := ⟨far_node_10010000_valid, far_node_10010001_valid⟩

private def far_node_10010010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_10010010_valid : far_node_10010010.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false true).half true false) := by decide +kernel

private def far_node_10010011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_10010011_valid : far_node_10010011.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false true).half true true) := by decide +kernel

private def far_node_1001001 : UniformFarTree := .split true far_node_10010010 far_node_10010011

private theorem far_node_1001001_valid : far_node_1001001.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false true) := ⟨far_node_10010010_valid, far_node_10010011_valid⟩

private def far_node_100100 : UniformFarTree := .split false far_node_1001000 far_node_1001001

private theorem far_node_100100_valid : far_node_100100.Valid (((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false) := ⟨far_node_1001000_valid, far_node_1001001_valid⟩

private def far_node_10010100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩
]

private theorem far_node_10010100_valid : far_node_10010100.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true).half false false).half true false) := by decide +kernel

private def far_node_10010101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_10010101_valid : far_node_10010101.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true).half false false).half true true) := by decide +kernel

private def far_node_1001010 : UniformFarTree := .split true far_node_10010100 far_node_10010101

private theorem far_node_1001010_valid : far_node_1001010.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true).half false false) := ⟨far_node_10010100_valid, far_node_10010101_valid⟩

private def far_node_1001011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_1001011_valid : far_node_1001011.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true).half false true) := by decide +kernel

private def far_node_100101 : UniformFarTree := .split false far_node_1001010 far_node_1001011

private theorem far_node_100101_valid : far_node_100101.Valid (((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true) := ⟨far_node_1001010_valid, far_node_1001011_valid⟩

private def far_node_10010 : UniformFarTree := .split true far_node_100100 far_node_100101

private theorem far_node_10010_valid : far_node_10010.Valid ((((((farRectRoot).half false true).half true false).half false false).half true true).half false false) := ⟨far_node_100100_valid, far_node_100101_valid⟩

private def far_node_1001100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1001100_valid : far_node_1001100.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true false).half false false) := by decide +kernel

private def far_node_1001101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1001101_valid : far_node_1001101.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true false).half false true) := by decide +kernel

private def far_node_100110 : UniformFarTree := .split false far_node_1001100 far_node_1001101

private theorem far_node_100110_valid : far_node_100110.Valid (((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true false) := ⟨far_node_1001100_valid, far_node_1001101_valid⟩

private def far_node_1001110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩,
    ⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1001110_valid : far_node_1001110.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true true).half false false) := by decide +kernel

private def far_node_1001111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩,
    ⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1001111_valid : far_node_1001111.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true true).half false true) := by decide +kernel

private def far_node_100111 : UniformFarTree := .split false far_node_1001110 far_node_1001111

private theorem far_node_100111_valid : far_node_100111.Valid (((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true true) := ⟨far_node_1001110_valid, far_node_1001111_valid⟩

private def far_node_10011 : UniformFarTree := .split true far_node_100110 far_node_100111

private theorem far_node_10011_valid : far_node_10011.Valid ((((((farRectRoot).half false true).half true false).half false false).half true true).half false true) := ⟨far_node_100110_valid, far_node_100111_valid⟩

private def far_node_1001 : UniformFarTree := .split false far_node_10010 far_node_10011

private theorem far_node_1001_valid : far_node_1001.Valid (((((farRectRoot).half false true).half true false).half false false).half true true) := ⟨far_node_10010_valid, far_node_10011_valid⟩

private def far_node_100 : UniformFarTree := .split true far_node_1000 far_node_1001

private theorem far_node_100_valid : far_node_100.Valid ((((farRectRoot).half false true).half true false).half false false) := ⟨far_node_1000_valid, far_node_1001_valid⟩

private def far_node_1010000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_1010000_valid : far_node_1010000.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true false).half false false) := by decide +kernel

private def far_node_1010001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_1010001_valid : far_node_1010001.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true false).half false true) := by decide +kernel

private def far_node_101000 : UniformFarTree := .split false far_node_1010000 far_node_1010001

private theorem far_node_101000_valid : far_node_101000.Valid (((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true false) := ⟨far_node_1010000_valid, far_node_1010001_valid⟩

private def far_node_1010010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩
]

private theorem far_node_1010010_valid : far_node_1010010.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true true).half false false) := by decide +kernel

private def far_node_1010011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩
]

private theorem far_node_1010011_valid : far_node_1010011.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true true).half false true) := by decide +kernel

private def far_node_101001 : UniformFarTree := .split false far_node_1010010 far_node_1010011

private theorem far_node_101001_valid : far_node_101001.Valid (((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true true) := ⟨far_node_1010010_valid, far_node_1010011_valid⟩

private def far_node_10100 : UniformFarTree := .split true far_node_101000 far_node_101001

private theorem far_node_10100_valid : far_node_10100.Valid ((((((farRectRoot).half false true).half true false).half false true).half true false).half false false) := ⟨far_node_101000_valid, far_node_101001_valid⟩

private def far_node_1010100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩
]

private theorem far_node_1010100_valid : far_node_1010100.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true false).half false false) := by decide +kernel

private def far_node_1010101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩
]

private theorem far_node_1010101_valid : far_node_1010101.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true false).half false true) := by decide +kernel

private def far_node_101010 : UniformFarTree := .split false far_node_1010100 far_node_1010101

private theorem far_node_101010_valid : far_node_101010.Valid (((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true false) := ⟨far_node_1010100_valid, far_node_1010101_valid⟩

private def far_node_1010110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩,
    ⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_1010110_valid : far_node_1010110.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true true).half false false) := by decide +kernel

private def far_node_1010111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩,
    ⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_1010111_valid : far_node_1010111.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true true).half false true) := by decide +kernel

private def far_node_101011 : UniformFarTree := .split false far_node_1010110 far_node_1010111

private theorem far_node_101011_valid : far_node_101011.Valid (((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true true) := ⟨far_node_1010110_valid, far_node_1010111_valid⟩

private def far_node_10101 : UniformFarTree := .split true far_node_101010 far_node_101011

private theorem far_node_10101_valid : far_node_10101.Valid ((((((farRectRoot).half false true).half true false).half false true).half true false).half false true) := ⟨far_node_101010_valid, far_node_101011_valid⟩

private def far_node_1010 : UniformFarTree := .split false far_node_10100 far_node_10101

private theorem far_node_1010_valid : far_node_1010.Valid (((((farRectRoot).half false true).half true false).half false true).half true false) := ⟨far_node_10100_valid, far_node_10101_valid⟩

private def far_node_1011000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩,
    ⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_1011000_valid : far_node_1011000.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true false).half false false) := by decide +kernel

private def far_node_1011001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩,
    ⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_1011001_valid : far_node_1011001.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true false).half false true) := by decide +kernel

private def far_node_101100 : UniformFarTree := .split false far_node_1011000 far_node_1011001

private theorem far_node_101100_valid : far_node_101100.Valid (((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true false) := ⟨far_node_1011000_valid, far_node_1011001_valid⟩

private def far_node_1011010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩,
    ⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1011010_valid : far_node_1011010.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true true).half false false) := by decide +kernel

private def far_node_1011011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩,
    ⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1011011_valid : far_node_1011011.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true true).half false true) := by decide +kernel

private def far_node_101101 : UniformFarTree := .split false far_node_1011010 far_node_1011011

private theorem far_node_101101_valid : far_node_101101.Valid (((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true true) := ⟨far_node_1011010_valid, far_node_1011011_valid⟩

private def far_node_10110 : UniformFarTree := .split true far_node_101100 far_node_101101

private theorem far_node_10110_valid : far_node_10110.Valid ((((((farRectRoot).half false true).half true false).half false true).half true true).half false false) := ⟨far_node_101100_valid, far_node_101101_valid⟩

private def far_node_1011100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩,
    ⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩
]

private theorem far_node_1011100_valid : far_node_1011100.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true false).half false false) := by decide +kernel

private def far_node_1011101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩,
    ⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩
]

private theorem far_node_1011101_valid : far_node_1011101.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true false).half false true) := by decide +kernel

private def far_node_101110 : UniformFarTree := .split false far_node_1011100 far_node_1011101

private theorem far_node_101110_valid : far_node_101110.Valid (((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true false) := ⟨far_node_1011100_valid, far_node_1011101_valid⟩

private def far_node_1011110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩,
    ⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_1011110_valid : far_node_1011110.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true true).half false false) := by decide +kernel

private def far_node_1011111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩,
    ⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_1011111_valid : far_node_1011111.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true true).half false true) := by decide +kernel

private def far_node_101111 : UniformFarTree := .split false far_node_1011110 far_node_1011111

private theorem far_node_101111_valid : far_node_101111.Valid (((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true true) := ⟨far_node_1011110_valid, far_node_1011111_valid⟩

private def far_node_10111 : UniformFarTree := .split true far_node_101110 far_node_101111

private theorem far_node_10111_valid : far_node_10111.Valid ((((((farRectRoot).half false true).half true false).half false true).half true true).half false true) := ⟨far_node_101110_valid, far_node_101111_valid⟩

private def far_node_1011 : UniformFarTree := .split false far_node_10110 far_node_10111

private theorem far_node_1011_valid : far_node_1011.Valid (((((farRectRoot).half false true).half true false).half false true).half true true) := ⟨far_node_10110_valid, far_node_10111_valid⟩

private def far_node_101 : UniformFarTree := .split true far_node_1010 far_node_1011

private theorem far_node_101_valid : far_node_101.Valid ((((farRectRoot).half false true).half true false).half false true) := ⟨far_node_1010_valid, far_node_1011_valid⟩

private def far_node_10 : UniformFarTree := .split false far_node_100 far_node_101

private theorem far_node_10_valid : far_node_10.Valid (((farRectRoot).half false true).half true false) := ⟨far_node_100_valid, far_node_101_valid⟩

private def far_node_1100000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩,
    ⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1100000_valid : far_node_1100000.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true false).half false false) := by decide +kernel

private def far_node_1100001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩,
    ⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩⟩,
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_1100001_valid : far_node_1100001.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true false).half false true) := by decide +kernel

private def far_node_110000 : UniformFarTree := .split false far_node_1100000 far_node_1100001

private theorem far_node_110000_valid : far_node_110000.Valid (((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true false) := ⟨far_node_1100000_valid, far_node_1100001_valid⟩

private def far_node_1100010 : UniformFarTree := .excluded

private theorem far_node_1100010_valid : far_node_1100010.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true true).half false false) := by decide +kernel

private def far_node_1100011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩,
    ⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩
]

private theorem far_node_1100011_valid : far_node_1100011.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true true).half false true) := by decide +kernel

private def far_node_110001 : UniformFarTree := .split false far_node_1100010 far_node_1100011

private theorem far_node_110001_valid : far_node_110001.Valid (((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true true) := ⟨far_node_1100010_valid, far_node_1100011_valid⟩

private def far_node_11000 : UniformFarTree := .split true far_node_110000 far_node_110001

private theorem far_node_11000_valid : far_node_11000.Valid ((((((farRectRoot).half false true).half true true).half false false).half true false).half false false) := ⟨far_node_110000_valid, far_node_110001_valid⟩

private def far_node_1100100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩,
    ⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩
]

private theorem far_node_1100100_valid : far_node_1100100.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true false).half false false) := by decide +kernel

private def far_node_1100101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩,
    ⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_1100101_valid : far_node_1100101.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true false).half false true) := by decide +kernel

private def far_node_110010 : UniformFarTree := .split false far_node_1100100 far_node_1100101

private theorem far_node_110010_valid : far_node_110010.Valid (((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true false) := ⟨far_node_1100100_valid, far_node_1100101_valid⟩

private def far_node_1100110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩,
    ⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1100110_valid : far_node_1100110.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true true).half false false) := by decide +kernel

private def far_node_1100111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩,
    ⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩⟩,
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_1100111_valid : far_node_1100111.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true true).half false true) := by decide +kernel

private def far_node_110011 : UniformFarTree := .split false far_node_1100110 far_node_1100111

private theorem far_node_110011_valid : far_node_110011.Valid (((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true true) := ⟨far_node_1100110_valid, far_node_1100111_valid⟩

private def far_node_11001 : UniformFarTree := .split true far_node_110010 far_node_110011

private theorem far_node_11001_valid : far_node_11001.Valid ((((((farRectRoot).half false true).half true true).half false false).half true false).half false true) := ⟨far_node_110010_valid, far_node_110011_valid⟩

private def far_node_1100 : UniformFarTree := .split false far_node_11000 far_node_11001

private theorem far_node_1100_valid : far_node_1100.Valid (((((farRectRoot).half false true).half true true).half false false).half true false) := ⟨far_node_11000_valid, far_node_11001_valid⟩

private def far_node_11010 : UniformFarTree := .excluded

private theorem far_node_11010_valid : far_node_11010.Valid ((((((farRectRoot).half false true).half true true).half false false).half true true).half false false) := by decide +kernel

private def far_node_1101100 : UniformFarTree := .excluded

private theorem far_node_1101100_valid : far_node_1101100.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true true).half false true).half true false).half false false) := by decide +kernel

private def far_node_1101101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩,
    ⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩
]

private theorem far_node_1101101_valid : far_node_1101101.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true true).half false true).half true false).half false true) := by decide +kernel

private def far_node_110110 : UniformFarTree := .split false far_node_1101100 far_node_1101101

private theorem far_node_110110_valid : far_node_110110.Valid (((((((farRectRoot).half false true).half true true).half false false).half true true).half false true).half true false) := ⟨far_node_1101100_valid, far_node_1101101_valid⟩

private def far_node_110111 : UniformFarTree := .excluded

private theorem far_node_110111_valid : far_node_110111.Valid (((((((farRectRoot).half false true).half true true).half false false).half true true).half false true).half true true) := by decide +kernel

private def far_node_11011 : UniformFarTree := .split true far_node_110110 far_node_110111

private theorem far_node_11011_valid : far_node_11011.Valid ((((((farRectRoot).half false true).half true true).half false false).half true true).half false true) := ⟨far_node_110110_valid, far_node_110111_valid⟩

private def far_node_1101 : UniformFarTree := .split false far_node_11010 far_node_11011

private theorem far_node_1101_valid : far_node_1101.Valid (((((farRectRoot).half false true).half true true).half false false).half true true) := ⟨far_node_11010_valid, far_node_11011_valid⟩

private def far_node_110 : UniformFarTree := .split true far_node_1100 far_node_1101

private theorem far_node_110_valid : far_node_110.Valid ((((farRectRoot).half false true).half true true).half false false) := ⟨far_node_1100_valid, far_node_1101_valid⟩

private def far_node_1110000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩,
    ⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1110000_valid : far_node_1110000.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true false).half false false) := by decide +kernel

private def far_node_1110001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩,
    ⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1110001_valid : far_node_1110001.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true false).half false true) := by decide +kernel

private def far_node_111000 : UniformFarTree := .split false far_node_1110000 far_node_1110001

private theorem far_node_111000_valid : far_node_111000.Valid (((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true false) := ⟨far_node_1110000_valid, far_node_1110001_valid⟩

private def far_node_1110010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩,
    ⟨⟨(22217024716017/5000000000000:ℚ), (44434216679153/10000000000000:ℚ)⟩, ⟨41, 32, 1⟩, ⟨22217024716017, 20000000000000, 2⟩, ⟨44434216679153, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩
]

private theorem far_node_1110010_valid : far_node_1110010.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true true).half false false) := by decide +kernel

private def far_node_1110011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩,
    ⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_1110011_valid : far_node_1110011.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true true).half false true) := by decide +kernel

private def far_node_111001 : UniformFarTree := .split false far_node_1110010 far_node_1110011

private theorem far_node_111001_valid : far_node_111001.Valid (((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true true) := ⟨far_node_1110010_valid, far_node_1110011_valid⟩

private def far_node_11100 : UniformFarTree := .split true far_node_111000 far_node_111001

private theorem far_node_11100_valid : far_node_11100.Valid ((((((farRectRoot).half false true).half true true).half false true).half true false).half false false) := ⟨far_node_111000_valid, far_node_111001_valid⟩

private def far_node_1110100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩,
    ⟨⟨(22217024716017/5000000000000:ℚ), (44434216679153/10000000000000:ℚ)⟩, ⟨41, 32, 1⟩, ⟨22217024716017, 20000000000000, 2⟩, ⟨44434216679153, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1110100_valid : far_node_1110100.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true false).half false false) := by decide +kernel

private def far_node_1110101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩,
    ⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1110101_valid : far_node_1110101.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true false).half false true) := by decide +kernel

private def far_node_111010 : UniformFarTree := .split false far_node_1110100 far_node_1110101

private theorem far_node_111010_valid : far_node_111010.Valid (((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true false) := ⟨far_node_1110100_valid, far_node_1110101_valid⟩

private def far_node_1110110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩,
    ⟨⟨(47918162464019/10000000000000:ℚ), (23959175977081/5000000000000:ℚ)⟩, ⟨43, 32, 1⟩, ⟨47918162464019, 40000000000000, 2⟩, ⟨23959175977081, 20000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1110110_valid : far_node_1110110.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true true).half false false) := by decide +kernel

private def far_node_1110111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(22217024716017/5000000000000:ℚ), (44434216679153/10000000000000:ℚ)⟩, ⟨41, 32, 1⟩, ⟨22217024716017, 20000000000000, 2⟩, ⟨44434216679153, 40000000000000, 2⟩⟩,
    ⟨⟨(1242409475823/250000000000:ℚ), (49696580124939/10000000000000:ℚ)⟩, ⟨11, 8, 1⟩, ⟨1242409475823, 1000000000000, 2⟩, ⟨49696580124939, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1110111_valid : far_node_1110111.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true true).half false true) := by decide +kernel

private def far_node_111011 : UniformFarTree := .split false far_node_1110110 far_node_1110111

private theorem far_node_111011_valid : far_node_111011.Valid (((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true true) := ⟨far_node_1110110_valid, far_node_1110111_valid⟩

private def far_node_11101 : UniformFarTree := .split true far_node_111010 far_node_111011

private theorem far_node_11101_valid : far_node_11101.Valid ((((((farRectRoot).half false true).half true true).half false true).half true false).half false true) := ⟨far_node_111010_valid, far_node_111011_valid⟩

private def far_node_1110 : UniformFarTree := .split false far_node_11100 far_node_11101

private theorem far_node_1110_valid : far_node_1110.Valid (((((farRectRoot).half false true).half true true).half false true).half true false) := ⟨far_node_11100_valid, far_node_11101_valid⟩

private def far_node_111100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩,
    ⟨⟨(1242409475823/250000000000:ℚ), (49696580124939/10000000000000:ℚ)⟩, ⟨11, 8, 1⟩, ⟨1242409475823, 1000000000000, 2⟩, ⟨49696580124939, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_111100_valid : far_node_111100.Valid (((((((farRectRoot).half false true).half true true).half false true).half true true).half false false).half true false) := by decide +kernel

private def far_node_111101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩,
    ⟨⟨(26661995422689/5000000000000:ℚ), (53324216097629/10000000000000:ℚ)⟩, ⟨23, 16, 1⟩, ⟨26661995422689, 20000000000000, 2⟩, ⟨53324216097629, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩
]

private theorem far_node_111101_valid : far_node_111101.Valid (((((((farRectRoot).half false true).half true true).half false true).half true true).half false false).half true true) := by decide +kernel

private def far_node_11110 : UniformFarTree := .split true far_node_111100 far_node_111101

private theorem far_node_11110_valid : far_node_11110.Valid ((((((farRectRoot).half false true).half true true).half false true).half true true).half false false) := ⟨far_node_111100_valid, far_node_111101_valid⟩

private def far_node_111110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩,
    ⟨⟨(26661995422689/5000000000000:ℚ), (53324216097629/10000000000000:ℚ)⟩, ⟨23, 16, 1⟩, ⟨26661995422689, 20000000000000, 2⟩, ⟨53324216097629, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_111110_valid : far_node_111110.Valid (((((((farRectRoot).half false true).half true true).half false true).half true true).half false true).half true false) := by decide +kernel

private def far_node_111111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1242409475823/250000000000:ℚ), (49696580124939/10000000000000:ℚ)⟩, ⟨11, 8, 1⟩, ⟨1242409475823, 1000000000000, 2⟩, ⟨49696580124939, 40000000000000, 2⟩⟩,
    ⟨⟨(57045068225467/10000000000000:ℚ), (7130664863459/1250000000000:ℚ)⟩, ⟨3, 2, 1⟩, ⟨57045068225467, 40000000000000, 2⟩, ⟨7130664863459, 5000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_111111_valid : far_node_111111.Valid (((((((farRectRoot).half false true).half true true).half false true).half true true).half false true).half true true) := by decide +kernel

private def far_node_11111 : UniformFarTree := .split true far_node_111110 far_node_111111

private theorem far_node_11111_valid : far_node_11111.Valid ((((((farRectRoot).half false true).half true true).half false true).half true true).half false true) := ⟨far_node_111110_valid, far_node_111111_valid⟩

private def far_node_1111 : UniformFarTree := .split false far_node_11110 far_node_11111

private theorem far_node_1111_valid : far_node_1111.Valid (((((farRectRoot).half false true).half true true).half false true).half true true) := ⟨far_node_11110_valid, far_node_11111_valid⟩

private def far_node_111 : UniformFarTree := .split true far_node_1110 far_node_1111

private theorem far_node_111_valid : far_node_111.Valid ((((farRectRoot).half false true).half true true).half false true) := ⟨far_node_1110_valid, far_node_1111_valid⟩

private def far_node_11 : UniformFarTree := .split false far_node_110 far_node_111

private theorem far_node_11_valid : far_node_11.Valid (((farRectRoot).half false true).half true true) := ⟨far_node_110_valid, far_node_111_valid⟩

private def far_node_1 : UniformFarTree := .split true far_node_10 far_node_11

private theorem far_node_1_valid : far_node_1.Valid ((farRectRoot).half false true) := ⟨far_node_10_valid, far_node_11_valid⟩

theorem uniform_far_subtree_certificate {x y : ℝ}
    (hx₀ : ((1/2:ℚ):ℝ)≤x) (hx₁ : x≤((1:ℚ):ℝ))
    (hy₀ : ((0:ℚ):ℝ)≤y) (hy₁ : y≤((1:ℚ):ℝ))
    (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have ax : (((farRectRoot).half false true)).horizontal.lo=(1/2:ℚ) := by decide +kernel
  have bx : (((farRectRoot).half false true)).horizontal.hi=(1:ℚ) := by decide +kernel
  have ay : (((farRectRoot).half false true)).vertical.lo=(0:ℚ) := by decide +kernel
  have by' : (((farRectRoot).half false true)).vertical.hi=(1:ℚ) := by decide +kernel
  exact UniformFarTree.sound far_node_1_valid
    (by simpa only [RatInterval.Contains,ax,bx] using And.intro hx₀ hx₁)
    (by simpa only [RatInterval.Contains,ay,by'] using And.intro hy₀ hy₁) hOrder hTail
end

section
open HlawkaSchatten.Threshold

private theorem uniform_moments_explicit (q x y : ℝ) :
    farMoments q x y=![|1+x+y|^q/3,|1-x-y|^q/3,|-1+x-y|^q/3,|-1-x+y|^q/3] := by
  funext i
  fin_cases i <;> rfl
end

section
open HlawkaSchatten.Threshold

theorem uniform_far_sorted_certificate {x y : ℝ} (hx₀ : 0≤x) (hx₁ : x≤1)
    (hy₀ : 0≤y) (hy₁ : y≤1) (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have htail : (7/25:ℝ)≤x+y := by norm_num [uniformTailSplit] at hTail; exact hTail
  by_cases h₀ : x≤(1/4:ℝ)
  · simpa [farSlack,farVariance,uniform_moments_explicit,allPairs,criticalQ,uniformRadius,
    uniformAxisGain,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three] using
      HlawkaSchatten.LpThreshold.uniform_far_ray_first_band x y hx₀ h₀ hy₀ hOrder htail
  by_cases h₁ : x≤(1/2:ℝ)
  · simpa [farSlack,farVariance,uniform_moments_explicit,allPairs,criticalQ,uniformRadius,
    uniformAxisGain,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three] using
      HlawkaSchatten.LpThreshold.uniform_far_ray_second_band x y (le_of_not_ge h₀) h₁ hy₀ hOrder htail
  exact uniform_far_subtree_certificate (x:=x) (y:=y)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (le_of_not_ge h₁ : (1/2:ℝ)≤x))
    (by simpa only [Rat.cast_one] using hx₁)
    (by simpa only [Rat.cast_zero] using hy₀)
    (by simpa only [Rat.cast_one] using hy₁) hOrder hTail
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2200000

local notation "qC" => criticalQ
local notation "uR" => (13/200:ℝ)
local notation "uK" => (7/4:ℝ)
local notation "uA" => (67/50:ℝ)
local notation "uS" => (7/25:ℝ)

private theorem uniform_vec_three_two {R : Type*} (a b c : R) :
    (![a,b,c] : Fin 3 → R) 2=c := rfl

private theorem uniform_chart_rhs (a : Fin 3 → ℝ) (j : Fin 3) (b c : ℝ) :
    (∑ k,a k*moment qC (rayPoint j b c k))=
      a j+a (rayLeft j)*moment qC b+a (rayRight j)*moment qC c := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [rayPoint,rayLeft,rayRight,uniform_vec_three_two,moment] <;> ring

theorem uniform_near_chart {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hw : ∀ i,0≤w i) (hD : ∑ i,(w i-1/4)^2≤uR^2)
    (j : Fin 3) (b c : ℝ) (hTail : |b|+|c|≤uS) :
    RayBudget qC w (uniformCoefficients w) (rayPoint j b c) (uK*walshImbalance w j) := by
  let η := walshImbalance w
  let x := fun i : Fin 4 => (walshSign i j:ℝ)-uK*η j
  let L := fun k : Fin 3 => (qC/3)*(∑ i,w i*walshSign i k*signedMoment qC (x i))
  let a := uniformCoefficients w
  let S := uniformTailCurvature*uS^(2-qC)
  let gL := uniformGradient (η (rayRight j)) (η (rayLeft j))
  let gR := uniformGradient (η (rayLeft j)) (η (rayRight j))
  have hL : |L (rayLeft j)|≤gL := uniform_chart_gradient hW hD j _ _
    (fun i => by rw [mul_comm]; exact (walshSign_products i j).2.1)
  have hR : |L (rayRight j)|≤gR := uniform_chart_gradient hW hD j _ _
    (fun i => by rw [mul_comm]; exact (walshSign_products i j).2.2)
  have hB : 0≤moment qC b := Real.rpow_nonneg (abs_nonneg _) _
  have hC : 0≤moment qC c := Real.rpow_nonneg (abs_nonneg _) _
  have axis := uniform_axis_bound hW hw hD j
  change (∑ i,w i*moment qC (x i/2))≤1/3-uA*(η j)^2 at axis
  have linear {z g v : ℝ} (hg : 0≤g) (hz : |z|≤g) :
      z*v≤uniformFloor*moment qC v+uniformPenalty g := by
    calc
      _ ≤ |z| * |v| := by rw [←abs_mul]; exact le_abs_self _
      _ ≤ g*|v| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      _ ≤ _ := uniform_weighted_young hg (abs_nonneg _)
  have lineL := linear (uniformGradient_nonneg _ _) hL (v:=b)
  have lineR := linear (uniformGradient_nonneg _ _) hR (v:=c)
  have rem : uniformTailCurvature*(b^2+c^2)≤S*(moment qC b+moment qC c) := by
    calc
      _ ≤ uniformTailCurvature*(uS^(2-qC)*moment qC b+uS^(2-qC)*moment qC c) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (uniform_tail_square (by linarith only [hTail,abs_nonneg c]))
          (uniform_tail_square (by linarith only [hTail,abs_nonneg b])))
          uniformTailCurvature_nonneg
      _ = _ := by dsimp only [S]; ring
  have payL := mul_le_mul_of_nonneg_right (uniform_coefficients_ge_tail hW hD (rayLeft j)) hB
  have payR := mul_le_mul_of_nonneg_right (uniform_coefficients_ge_tail hW hD (rayRight j)) hC
  change (uniformFloor+S)*moment qC b≤a (rayLeft j)*moment qC b at payL
  change (uniformFloor+S)*moment qC c≤a (rayRight j)*moment qC c at payR
  have coeff : a j=1/3-uA*(η j)^2+uniformPenalty gL+uniformPenalty gR := rfl
  have T := uniform_chart_taylor hW hw hD j b c hTail
  change _≤(∑ i,w i*moment qC (x i/2))+L (rayLeft j)*b+L (rayRight j)*c+
    uniformTailCurvature*(b^2+c^2) at T
  unfold RayBudget
  rw [uniform_chart_rhs]
  refine T.trans ?_
  change _≤a j+a (rayLeft j)*moment qC b+a (rayRight j)*moment qC c
  linarith only [axis,lineL,lineR,rem,payL,payR,coeff]

theorem critical_scalar_budget_uniform_ball {w : Fin 4 → ℝ}
    (hW : ∑ i,w i=1) (hw : ∀ i,0≤w i)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) : ScalarBudget qC w 1 := by
  have ha (j : Fin 3) : 0≤uniformCoefficients w j := by
    have h := uniform_coefficients_ge_tail hW hD j
    exact (add_nonneg uniformFloor_positive.le
      (mul_nonneg uniformTailCurvature_nonneg (Real.rpow_nonneg (by norm_num) _))).trans h
  apply scalarBudget_of_charts (zero_lt_one.trans criticalQ_between_one_two.1) ha
    (uniform_coefficients_sum hW hD)
  intro j b c hb hc
  rcases le_total (|b|+|c|) uS with h | h
  · exact ⟨_,uniform_near_chart hW hw hD j b c h⟩
  · have hDist : ∑ i,(w i-1/4)^2≤(uniformRadius:ℝ)^2 := by
      norm_num [uniformRadius] at *
      exact hD
    have hGain (j : Fin 3) : (1:ℝ)/3-(uniformAxisGain:ℝ)*(walshImbalance w j)^2≤
        uniformCoefficients w j := by
      have eq : (uniformAxisGain:ℝ)=(67/50:ℝ) := by norm_num [uniformAxisGain]
      rw [eq]
      exact uniform_coefficients_floor w j
    have hTail : (uniformTailSplit:ℝ)≤|b|+|c| := by
      norm_num [uniformTailSplit] at *
      exact h
    exact ⟨0,uniform_far_chart hW hDist hGain (@uniform_far_sorted_certificate) j b c hb hc hTail⟩


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- A scalar budget controls the weighted average radius in every finite dimension. -/
theorem vector_power_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*(lpNorm q (fun j => (signCenters a b c i j-h j)/2))^q) ≤ k := by
  classical
  obtain ⟨α,hα,hαsum,hscalar⟩ := hbudget
  let x (i : ι) : Fin 3 → ℝ := fun j => ![a,b,c] j i
  choose h hh using fun i : ι => hscalar (x i)
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hcoord (j : ι) : (∑ i, w i*moment q (v i j)) ≤ ∑ i, α i*moment q (x j i) := by
    have he (i : Fin 4) : signCenters a b c i j = signCenters (x j 0) (x j 1) (x j 2) i := by
      fin_cases i <;> rfl
    simp_rw [v,he]
    exact hh j
  have hmass (i : Fin 4) : lpNorm q (v i)^q = ∑ j, moment q (v i j) := by
    simpa only [moment,Real.norm_eq_abs] using lpNorm_rpow (by positivity : 0 < q) (v i)
  have hpower : (∑ i, w i*lpNorm q (v i)^q) ≤ k := by
    simp_rw [hmass, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => hcoord j).trans ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, α j*1 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hn j) (hα j)
      _ ≤ k := by simpa only [mul_one] using hαsum
  exact ⟨h,hpower⟩

theorem vector_weighted_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*lpNorm q (fun j => (signCenters a b c i j-h j)/2)) ≤ k^(1/q) := by
  obtain ⟨h,hpower⟩ := vector_power_budget hq hw hsum hbudget a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hmean := Real.arith_mean_le_rpow_mean Finset.univ w (fun i => lpNorm q (v i))
    (fun i _ => hw i) hsum (fun i _ => lpNorm_nonneg q (v i)) hq
  have hpos : 0 ≤ ∑ i, w i*lpNorm q (v i)^q :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (lpNorm_nonneg q _) _)
  exact ⟨h,hmean.trans (Real.rpow_le_rpow hpos hpower (by positivity))⟩

theorem pair_support_identity {ι : Type*} [Fintype ι]
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0) (a b c h : ι → ℝ) :
    (∑ i, ∑ j, ((signCenters a b c i j-h j)/2)*f i j) =
      ∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j)) := by
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have he (j : ι) :
      (∑ i : Fin 4, v i j*f i j)=
        a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j) := by
    rw [Fin.sum_univ_four]
    change ((a j+b j+c j-h j)/2)*f 0 j+((a j-b j-c j-h j)/2)*f 1 j+
      ((-a j+b j-c j-h j)/2)*f 2 j+((-a j-b j+c j-h j)/2)*f 3 j = _
    linear_combination (-(a j+b j+c j+h j)/2)*(hz j)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => he j

theorem pair_support_from_scalar_budget {ι : Type*} [Fintype ι] {p q k : ℝ}
    (hpq : p.HolderConjugate q) (f : Fin 4 → ι → ℝ)
    (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (w : Fin 4 → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hw : ∀ i, 0 ≤ w i) (hsw : ∑ i, w i=1)
    (hweights : ∀ i, lpNorm p (f i)=S*w i)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    (∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j))) ≤ S*k^(1/q) := by
  obtain ⟨h,hh⟩ := vector_weighted_budget hpq.symm.lt.le hw hsw hbudget a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  rw [← pair_support_identity f hz a b c h]
  calc
    _ ≤ ∑ i, lpNorm p (f i)*lpNorm q (v i) := by
      apply Finset.sum_le_sum
      intro i _
      have H := Real.inner_le_Lp_mul_Lq Finset.univ (v i) (f i) hpq.symm
      simpa only [lpNorm,Real.norm_eq_abs,mul_comm] using H
    _ = S*(∑ i, w i*lpNorm q (v i)) := by
      simp_rw [hweights,mul_assoc,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hS

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

private theorem localReplay43_criticalP_gt_one : 1<criticalP := by
  have h : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have H := Real.strictMonoOn_log (show (3/2:ℝ)∈Set.Ioi 0 by norm_num)
    (show (3:ℝ)∈Set.Ioi 0 by norm_num) (show (3/2:ℝ)<3 by norm_num)
  exact (lt_div_iff₀ h).mpr (by simpa using H)

theorem critical_holder_conjugate : criticalP.HolderConjugate criticalQ := by
  have hlog : Real.log (3/2)=Real.log 3-Real.log 2 := by rw [Real.log_div (by norm_num) (by norm_num)]
  have h2 := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  have h3 := (Real.log_pos (show (1:ℝ)<3 by norm_num)).ne'
  have h32 := (Real.log_pos (show (1:ℝ)<3/2 by norm_num)).ne'
  have H := Real.HolderConjugate.conjExponent localReplay43_criticalP_gt_one
  have h : criticalP/(criticalP-1)=criticalQ := by
    have hn : criticalP-1≠0 := sub_ne_zero.mpr localReplay43_criticalP_gt_one.ne'
    rw [div_eq_iff hn]
    unfold criticalP criticalQ
    field_simp [h2,h3,h32]
    rw [hlog]
    ring
  simpa only [Real.conjExponent,h] using H

end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option Elab.async false

theorem ordinaryAnchor27095_lt_activation : (5419/2000:ℝ) < Real.log 3 / Real.log (3/2) := by
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3/2))).2
  have integers : (3:ℕ)^3419 < 2^5419 := by decide +kernel
  have powers : (3:ℝ)^3419 < 2^5419 := by exact_mod_cast integers
  have bound : (3/2:ℝ)^5419 < (3:ℝ)^2000 := by
    rw [div_pow, div_lt_iff₀ (by positivity), show (5419:ℕ)=3419+2000 by decide, pow_add]
    simpa only [mul_comm ((3:ℝ)^2000)] using mul_lt_mul_of_pos_right powers (by positivity : 0<(3:ℝ)^2000)
  have h := Real.log_lt_log (show 0<(3/2:ℝ)^5419 by positivity) bound
  rw [Real.log_pow, Real.log_pow] at h
  linarith only [h]

end HlawkaSchatten.DiagonalConstruction
end

section
open Set
open scoped BigOperators NNReal

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2200000

local notation "qC" => criticalQ
local notation "uR" => (13/200:ℝ)
local notation "uK" => (7/4:ℝ)
local notation "uA" => (67/50:ℝ)
local notation "uS" => (7/25:ℝ)

private theorem localReplay90_uniformPenalty_eq_factor (g : ℝ) :
    uniformPenalty g=uniformPenaltyFactor*g^uniformP := by
  unfold uniformPenalty uniformPenaltyFactor
  ring

private theorem localReplay90_uniformPenaltyFactor_nonneg : 0≤uniformPenaltyFactor := by
  rw [←mul_one uniformPenaltyFactor,←Real.one_rpow uniformP,←localReplay90_uniformPenalty_eq_factor]
  exact uniformPenalty_nonneg zero_le_one

private theorem localReplay90_uniformGradientMass_nonneg : 0≤uniformGradientMass := by
  unfold uniformGradientMass
  have hc := uniformAxisCurvature_nonneg
  have hq := criticalQ_between_one_two.1
  positivity

private theorem localReplay90_uniform_pair_penalty (x y : ℝ) :
    uniformPenalty (uniformGradient x y)+uniformPenalty (uniformGradient y x)≤
      uniformPenaltyFactor*uniformGradientMass^uniformP*(|x|^uniformP+|y|^uniformP) := by
  let s := uniformAxisCurvature*uK*uR
  let A := (1+s)/(1+2*s)
  let B := s/(1+2*s)
  have hs : 0≤s := mul_nonneg (mul_nonneg uniformAxisCurvature_nonneg (by norm_num)) (by norm_num)
  have hs' : 0<1+2*s := by linarith only [hs]
  have ha : 0≤A := div_nonneg (by linarith only [hs]) hs'.le
  have hb : 0≤B := div_nonneg hs hs'.le
  have hsum : A+B=1 := by dsimp [A,B]; field_simp [hs'.ne'] <;> ring
  have e (u v : ℝ) : uniformGradient u v=uniformGradientMass*(A * |u| + B * |v|) := by
    have H : uniformGradientMass=(2*qC/3)*(1+2*s) := by
      unfold uniformGradientMass
      dsimp [s]
      ring
    rw [H]
    unfold uniformGradient
    change (2*qC/3)*((1+s) * |u| + s * |v|) = _
    dsimp only [A,B]
    field_simp [hs'.ne'] <;> ring
  have hp : 1≤uniformP := (by norm_num : (1:ℝ)≤2).trans uniformP_gt_two.le
  have convex_power (u v : ℝ) :
      (A * |u| + B * |v|)^uniformP≤A*|u|^uniformP+B*|v|^uniformP := by
    have hu := abs_nonneg u
    have hv := abs_nonneg v
    have H := (moment_convex hp).2 (mem_univ |u|) (mem_univ |v|) ha hb hsum
    simpa only [smul_eq_mul,moment,abs_abs,abs_of_nonneg (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))]
      using H
  simp only [localReplay90_uniformPenalty_eq_factor,e,
    Real.mul_rpow localReplay90_uniformGradientMass_nonneg (add_nonneg (mul_nonneg ha (abs_nonneg _))
      (mul_nonneg hb (abs_nonneg _)))]
  have H := add_le_add (convex_power x y) (convex_power y x)
  have U : A*|x|^uniformP+B*|y|^uniformP+(A*|y|^uniformP+B*|x|^uniformP)=
      |x|^uniformP+|y|^uniformP := by
    calc
      _ = (A+B)*(|x|^uniformP+|y|^uniformP) := by ring
      _ = _ := by rw [hsum,one_mul]
  rw [U] at H
  have G := mul_le_mul_of_nonneg_left H (mul_nonneg localReplay90_uniformPenaltyFactor_nonneg
    (Real.rpow_nonneg localReplay90_uniformGradientMass_nonneg uniformP))
  nlinarith only [G]

private theorem localReplay90_uniform_imbalance_power {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) (j : Fin 3) :
    |walshImbalance w j|^uniformP≤uR^(uniformP-2)*(walshImbalance w j)^2 := by
  let x := walshImbalance w j
  have h := walshImbalance_abs_le hW (by norm_num) hD j
  have hp := uniformP_gt_two
  by_cases h0 : x=0
  · change |x|^uniformP≤uR^(uniformP-2)*x^2
    simp [h0,Real.zero_rpow (lt_trans (by norm_num : (0:ℝ)<2) hp).ne']
  · have hbase : 0 < |x| := abs_pos.mpr h0
    have hq : |x|^uniformP=|x|^(uniformP-2)*x^2 := by
      calc
        _ = |x|^(uniformP-2)*|x|^((2:ℕ):ℝ) := by rw [←Real.rpow_add hbase]; congr 1; push_cast; ring
        _ = _ := by rw [Real.rpow_natCast,sq_abs]
    change |x|^uniformP≤uR^(uniformP-2)*x^2
    rw [hq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase.le h (sub_nonneg.mpr hp.le))
      (sq_nonneg _)

theorem uniform_coefficients_sum_strict {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) (hDpos : 0<∑ i,(w i-1/4)^2) :
    (∑ j,uniformCoefficients w j)<1 := by
  let η := walshImbalance w
  let P := fun i j => uniformPenalty (uniformGradient (η i) (η j))
  let A := uniformPenaltyFactor*uniformGradientMass^uniformP
  have hA : 0≤A := mul_nonneg localReplay90_uniformPenaltyFactor_nonneg (Real.rpow_nonneg localReplay90_uniformGradientMass_nonneg _)
  have hGain : 2*A*uR^(uniformP-2)<uA := by
    have H := uniform_numeric_penalty
    push_cast at H
    have V : 2*(1-1/qC)*uniformGradientMass^uniformP*uR^(uniformP-2)/
        (qC*uniformFloor)^(uniformP-1)<uA := sub_pos.mp H
    calc
      _ = 2*(1-1/qC)*uniformGradientMass^uniformP*uR^(uniformP-2)/
          (qC*uniformFloor)^(uniformP-1) := by dsimp [A,uniformPenaltyFactor]; ring
      _ < _ := V
  have p01 : P 0 1+P 1 0≤A*(|η 0|^uniformP+|η 1|^uniformP) := localReplay90_uniform_pair_penalty _ _
  have p02 : P 0 2+P 2 0≤A*(|η 0|^uniformP+|η 2|^uniformP) := localReplay90_uniform_pair_penalty _ _
  have p12 : P 1 2+P 2 1≤A*(|η 1|^uniformP+|η 2|^uniformP) := localReplay90_uniform_pair_penalty _ _
  have hp (j : Fin 3) : |η j|^uniformP≤uR^(uniformP-2)*(η j)^2 :=
    localReplay90_uniform_imbalance_power hW hD j
  have H := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hp 0) (hp 1)) (hp 2))
    (mul_nonneg (by norm_num : (0:ℝ)≤2) hA)
  have hη : 0<(η 0)^2+(η 1)^2+(η 2)^2 := by
    rw [←walshImbalance_norm2 hW, Fin.sum_univ_three] at hDpos
    exact hDpos
  have G := mul_lt_mul_of_pos_right hGain hη
  rw [Fin.sum_univ_three]
  change (1/3-uA*(η 0)^2+P 2 1+P 1 2)+
    (1/3-uA*(η 1)^2+P 2 0+P 0 2)+(1/3-uA*(η 2)^2+P 1 0+P 0 1)<1
  nlinarith only [p01,p02,p12,H,G]

theorem critical_scalar_budget_uniform_ball_strict {w : Fin 4 → ℝ}
    (hW : ∑ i,w i=1) (hw : ∀ i,0≤w i)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) (hDpos : 0<∑ i,(w i-1/4)^2) :
    ∃ k : ℝ, 0≤k ∧ k<1 ∧ ScalarBudget qC w k := by
  have ha (j : Fin 3) : 0≤uniformCoefficients w j := by
    have h := uniform_coefficients_ge_tail hW hD j
    exact (add_nonneg uniformFloor_positive.le
      (mul_nonneg uniformTailCurvature_nonneg (Real.rpow_nonneg (by norm_num) _))).trans h
  refine ⟨∑ j,uniformCoefficients w j, Finset.sum_nonneg (fun j _ => ha j),
    uniform_coefficients_sum_strict hW hD hDpos, ?_⟩
  apply scalarBudget_of_charts (zero_lt_one.trans criticalQ_between_one_two.1) ha le_rfl
  intro j b c hb hc
  rcases le_total (|b|+|c|) uS with h | h
  · exact ⟨_,uniform_near_chart hW hw hD j b c h⟩
  · have hDist : ∑ i,(w i-1/4)^2≤(uniformRadius:ℝ)^2 := by
      norm_num [uniformRadius] at *
      exact hD
    have hGain (j : Fin 3) : (1:ℝ)/3-(uniformAxisGain:ℝ)*(walshImbalance w j)^2≤
        uniformCoefficients w j := by
      have eq : (uniformAxisGain:ℝ)=(67/50:ℝ) := by norm_num [uniformAxisGain]
      rw [eq]
      exact uniform_coefficients_floor w j
    have hTail : (uniformTailSplit:ℝ)≤|b|+|c| := by
      norm_num [uniformTailSplit] at *
      exact h
    exact ⟨0,uniform_far_chart hW hDist hGain (@uniform_far_sorted_certificate) j b c hb hc hTail⟩

private theorem localReplay90_norming_direction_exists {ι : Type*} [Fintype ι]
    {p q : ℝ} (hpq : p.HolderConjugate q) (x : ι → ℝ) :
    ∃ a : ι → ℝ, (∑ j, moment q (a j)) ≤ 1 ∧
      (∑ j, a j*x j)=lpNorm p x := by
  let v (i : ι) : ℝ≥0 := ⟨|x i|,abs_nonneg _⟩
  obtain ⟨g,hg,hG⟩ := (NNReal.isGreatest_Lp Finset.univ v hpq).1
  let a (i : ι) : ℝ := if 0 ≤ x i then (g i : ℝ) else -(g i : ℝ)
  have habs (i : ι) : |a i|=(g i : ℝ) := by
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
  have hmul (i : ι) : a i*x i=(v i : ℝ)*(g i : ℝ) := by
    change a i*x i= |x i| * (g i : ℝ)
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg h,mul_comm]
    · have hh := lt_of_not_ge h
      simp [a,h,abs_of_neg hh,mul_comm]
  refine ⟨a,?_,?_⟩
  · unfold moment
    simp_rw [habs]
    exact_mod_cast hg
  · simp_rw [hmul]
    have hG' := congrArg (fun t : ℝ≥0 => (t : ℝ)) hG
    simp only [NNReal.coe_rpow,NNReal.coe_sum,NNReal.coe_mul] at hG'
    have hv (i : ι) : (v i : ℝ)=|x i| := rfl
    simp_rw [hv] at hG' ⊢
    simpa only [lpNorm,Real.norm_eq_abs] using hG'

/-- A strict scalar budget forces a strict gap between the pair and row norm sums. -/
theorem pair_norm_sum_lt_of_strict_scalar_budget {ι : Type*} [Fintype ι] {p q k : ℝ}
    (hpq : p.HolderConjugate q) (f : Fin 4 → ι → ℝ)
    (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (w : Fin 4 → ℝ) (S : ℝ) (hS : 0<S) (hk₀ : 0≤k) (hk₁ : k<1)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hweights : ∀ i,lpNorm p (f i)=S*w i)
    (hbudget : ScalarBudget q w k) :
    lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)<S := by
  obtain ⟨a,ha,ha'⟩ := localReplay90_norming_direction_exists hpq (f 0+f 1)
  obtain ⟨b,hb,hb'⟩ := localReplay90_norming_direction_exists hpq (f 0+f 2)
  obtain ⟨c,hc,hc'⟩ := localReplay90_norming_direction_exists hpq (f 0+f 3)
  have hn (j : Fin 3) : (∑ i,moment q (![a,b,c] j i))≤1 := by
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  have bound := pair_support_from_scalar_budget hpq f hz w S hS.le hw hW hweights hbudget a b c hn
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at bound
  change (∑ j,a j*(f 0+f 1) j)+(∑ j,b j*(f 0+f 2) j)+(∑ j,c j*(f 0+f 3) j)≤_ at bound
  rw [ha',hb',hc'] at bound
  refine bound.trans_lt ?_
  have hpow : k^(1/q)<1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hk₀ hk₁ (one_div_pos.mpr hpq.symm.pos)
  simpa only [mul_one] using mul_lt_mul_of_pos_left hpow hS

/-- At the ordinary endpoint, nonuniform normalized row weights in the uniform ball force strictness. -/
theorem critical_pair_norm_sum_lt_of_uniform_ball {ι : Type*} [Fintype ι]
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (w : Fin 4 → ℝ) (S : ℝ) (hS : 0<S)
    (hW : ∑ i,w i=1) (hw : ∀ i,0≤w i) (hweights : ∀ i,lpNorm criticalP (f i)=S*w i)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) (hDpos : 0<∑ i,(w i-1/4)^2) :
    lpNorm criticalP (f 0+f 1)+lpNorm criticalP (f 0+f 2)+lpNorm criticalP (f 0+f 3)<S := by
  obtain ⟨k,hk₀,hk₁,hbudget⟩ := critical_scalar_budget_uniform_ball_strict hW hw hD hDpos
  exact pair_norm_sum_lt_of_strict_scalar_budget critical_holder_conjugate f hz w S hS hk₀ hk₁
    hw hW hweights hbudget

end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem localReplay97_rpow_add_strict {r a b : ℝ} (hr : 1<r) (ha : 0<a) (hb : 0<b) :
    a^r+b^r<(a+b)^r := by
  have hsum := add_pos ha hb
  have normalized (x : ℝ) (hx : 0<x) (cap : x<a+b) : (x/(a+b))^r<x/(a+b) := by
    have pos := div_pos hx hsum
    have bound := (div_lt_one hsum).mpr cap
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt pos bound hr
  have h := add_lt_add (normalized a ha (lt_add_of_pos_right _ hb))
    (normalized b hb (lt_add_of_pos_left _ ha))
  rw [Real.div_rpow ha.le hsum.le,Real.div_rpow hb.le hsum.le,← add_div,← add_div,div_self hsum.ne'] at h
  exact (div_lt_one (Real.rpow_pos_of_pos hsum _)).mp h

private theorem localReplay97_square_rpow_half (p t : ℝ) : (t^2)^(p/2)=|t|^p := by
  rw [← sq_abs,← Real.rpow_natCast _ 2,← Real.rpow_mul (abs_nonneg t)]
  congr 1
  push_cast
  ring

private theorem localReplay97_walsh_power_average_ge {p : ℝ} (hp : 2≤p) (a b c : ℝ) :
    (a^2+b^2+c^2)^(p/2)≤(1/4)*∑ i : Fin 4, |signCenters a b c i|^p := by
  let w (_ : Fin 4) := (1/4:ℝ)
  let X (i : Fin 4) := (signCenters a b c i)^2
  have mass : (∑ i,w i)=1 := by norm_num [w,Fin.sum_univ_four]
  have moment : (∑ i,w i*X i)=a^2+b^2+c^2 := by
    rw [Fin.sum_univ_four]
    change (1/4)*(a+b+c)^2+(1/4)*(a-b-c)^2+
      (1/4)*(-a+b-c)^2+(1/4)*(-a-b+c)^2=a^2+b^2+c^2
    ring
  have H := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w X
    (fun i _ => by dsimp [w]; norm_num) mass (fun i _ => sq_nonneg (signCenters a b c i))
    (show 1≤p/2 by linarith only [hp])
  rw [moment] at H
  simpa only [X,w,localReplay97_square_rpow_half,Finset.mul_sum] using H

theorem walsh_pair_power_le {p : ℝ} (hp : 2≤p) (a b c : ℝ) :
    |a|^p+|b|^p+|c|^p≤(1/4)*∑ i : Fin 4, |signCenters a b c i|^p := by
  have exponent : 1≤p/2 := by linarith only [hp]
  have ab := Real.add_rpow_le_rpow_add (sq_nonneg a) (sq_nonneg b) exponent
  have abc := Real.add_rpow_le_rpow_add (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg c) exponent
  simp only [localReplay97_square_rpow_half] at ab abc
  exact (add_le_add ab le_rfl).trans (abc.trans (localReplay97_walsh_power_average_ge hp _ _ _))

private theorem localReplay97_strict_two_powers {p a b c : ℝ} (hp : 2<p) (ha : a≠0) (hb : b≠0) :
    |a|^p+|b|^p+|c|^p<(a^2+b^2+c^2)^(p/2) := by
  have ab := localReplay97_rpow_add_strict (show 1<p/2 by linarith only [hp]) (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
  have abc := Real.add_rpow_le_rpow_add (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg c)
    (show 1≤p/2 by linarith only [hp])
  simp only [localReplay97_square_rpow_half] at ab abc
  exact (add_lt_add_of_lt_of_le ab le_rfl).trans_le abc

theorem walsh_pair_power_lt_of_overlap {p : ℝ} (hp : 2<p) {a b c : ℝ}
    (overlap : (a≠0 ∧ b≠0) ∨ (a≠0 ∧ c≠0) ∨ (b≠0 ∧ c≠0)) :
    |a|^p+|b|^p+|c|^p<(1/4)*∑ i : Fin 4, |signCenters a b c i|^p := by
  apply lt_of_lt_of_le _ (localReplay97_walsh_power_average_ge hp.le a b c)
  rcases overlap with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
  · exact localReplay97_strict_two_powers (c:=c) hp ha hb
  · simpa only [add_right_comm] using localReplay97_strict_two_powers (c:=b) hp ha hc
  · simpa only [add_comm,add_left_comm,add_assoc] using localReplay97_strict_two_powers (c:=a) hp hb hc

/-- At the critical power, an ordinary equality with four equal row norms
has disjoint pair supports and three equal pair norms. -/
theorem endpoint_equal_row_norm_pair_rigidity {p R : ℝ} (hp : 2<p)
    (critical : (3/2:ℝ)^p=3) (hR : 0<R) (P : PairSignMatrix)
    (rows : ∀ i, lpNorm p (pairOrbitRow P i)=R) (total : lpNorm p (pairOrbitTotal P)=R)
    (equality : (∑ i, lpNorm p (P i))=4*R) :
    (∀ j : Fin 3, ¬((P 0 j≠0 ∧ P 1 j≠0) ∨ (P 0 j≠0 ∧ P 2 j≠0) ∨ (P 1 j≠0 ∧ P 2 j≠0))) ∧
      ∀ i, lpNorm p (P i)=4*R/3 := by
  have hp₀ : 0<p := by linarith only [hp]
  let W := signCenters (P 0) (P 1) (P 2)
  have w₀ : W 0=(2:ℝ)•pairOrbitTotal P := by
    ext j
    change P 0 j+P 1 j+P 2 j=2*((1/2)*(P 0 j+P 1 j+P 2 j))
    ring
  have w₁ : W 1=(-2:ℝ)•pairOrbitRow P 0 := by
    ext j
    change P 0 j-P 1 j-P 2 j=(-2)*((1/2)*(P 0 j+P 1 j+P 2 j)-P 0 j)
    ring
  have w₂ : W 2=(-2:ℝ)•pairOrbitRow P 1 := by
    ext j
    change -P 0 j+P 1 j-P 2 j=(-2)*((1/2)*(P 0 j+P 1 j+P 2 j)-P 1 j)
    ring
  have w₃ : W 3=(-2:ℝ)•pairOrbitRow P 2 := by
    ext j
    change -P 0 j-P 1 j+P 2 j=(-2)*((1/2)*(P 0 j+P 1 j+P 2 j)-P 2 j)
    ring
  have walsh_norm (i : Fin 4) : lpNorm p (W i)=2*R := by
    fin_cases i
    · change lpNorm p (W 0)=_
      rw [w₀,lpNorm_smul hp₀,total]
      norm_num
    · change lpNorm p (W 1)=_
      rw [w₁,lpNorm_smul hp₀,rows 0]
      norm_num
    · change lpNorm p (W 2)=_
      rw [w₂,lpNorm_smul hp₀,rows 1]
      norm_num
    · change lpNorm p (W 3)=_
      rw [w₃,lpNorm_smul hp₀,rows 2]
      norm_num
  let source (j : Fin 3) := |P 0 j|^p+|P 1 j|^p+|P 2 j|^p
  let target (j : Fin 3) := (1/4)*∑ i : Fin 4, |W i j|^p
  let n (i : Fin 3) := lpNorm p (P i)
  have basis (i : Fin 4) (j : Fin 3) : W i j=signCenters (P 0 j) (P 1 j) (P 2 j) i := by
    fin_cases i <;> rfl
  have term (j : Fin 3) : source j≤target j := by
    simpa only [source,target,basis] using walsh_pair_power_le hp.le (P 0 j) (P 1 j) (P 2 j)
  have sum_source : (∑ j,source j)=(∑ i,n i^p) := by
    simp only [source,Finset.sum_add_distrib,Fin.sum_univ_three] at ⊢
    simp only [n,← powerSum_eq_lpNorm_rpow hp₀,powerSum,Fin.sum_univ_three]
  have sum_target : (∑ j,target j)=(2*R)^p := by
    unfold target
    rw [← Finset.mul_sum,Finset.sum_comm]
    have powers (i : Fin 4) : (∑ j, |W i j|^p)=(2*R)^p :=
      (powerSum_eq_lpNorm_rpow hp₀ (W i)).trans (congrArg (fun v : ℝ => v^p) (walsh_norm i))
    simp_rw [powers]
    rw [Fin.sum_univ_four]
    ring
  have upper := Finset.sum_le_sum (s:=Finset.univ) fun j _ => term j
  rw [sum_source,sum_target] at upper
  let w (_ : Fin 3) := (1/3:ℝ)
  have weights (i : Fin 3) : 0<w i := by dsimp only [w]; norm_num
  have mass : (∑ i,w i)=1 := by norm_num [w,Fin.sum_univ_three]
  have mean : (∑ i,w i*n i)=4*R/3 := by
    change (∑ i, (1/3:ℝ)*lpNorm p (P i))=4*R/3
    rw [← Finset.mul_sum,equality]
    ring
  have mean_power : (4*R/3)^p=(1/3)*(2*R)^p := by
    rw [show 4*R/3=(3/2:ℝ)⁻¹*(2*R) by ring,
      Real.mul_rpow (by norm_num) (by positivity),Real.inv_rpow (by norm_num : 0≤(3/2:ℝ)),critical]
    ring
  have convexity := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w n
    (fun i _ => (weights i).le) mass (fun i _ => lpNorm_nonneg p (P i)) (by linarith only [hp])
  rw [mean,mean_power] at convexity
  simp only [w,← Finset.mul_sum] at convexity
  have sums_equal : (∑ i,n i^p)=(2*R)^p := le_antisymm upper (by linarith only [convexity])
  constructor
  · intro j overlap
    have strict : source j<target j := by
      simpa only [source,target,basis] using walsh_pair_power_lt_of_overlap hp overlap
    have global_lt := Finset.sum_lt_sum (s:=Finset.univ)
      (fun k _ => term k) ⟨j,Finset.mem_univ j,strict⟩
    rw [sum_source,sum_target,sums_equal] at global_lt
    exact (lt_irrefl _) global_lt
  · have hp₁ : 1<p := by linarith only [hp]
    have jensen_eq : ((∑ i,w i•n i):ℝ)^p = ∑ i,w i•(n i)^p := by
      simp only [smul_eq_mul,mean,mean_power,w,← Finset.mul_sum,sums_equal]
    have all_equal := ((strictConvexOn_rpow hp₁).map_sum_eq_iff_of_pos
      (t:=Finset.univ) (fun i _ => weights i) mass
      (fun i _ => show n i∈Set.Ici 0 from lpNorm_nonneg p (P i))).mp jensen_eq
    intro i
    have same : ∀ k : Fin 3, lpNorm p (P k)=lpNorm p (P i) :=
      fun k => all_equal (Finset.mem_univ k) (Finset.mem_univ i)
    simp_rw [same] at equality
    rw [Fin.sum_univ_three] at equality
    linarith only [equality]

open HlawkaSchatten.DiagonalCutoff4

private theorem localReplay97_pair_axis_norm {p : ℝ} (hp : 0<p) (j : Fin 3) :
    lpNorm p (Pi.single j (1:ℝ))=1 := by
  unfold lpNorm
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ different
    simp [Pi.single_eq_of_ne different,Real.zero_rpow hp.ne']
  · simp

/-- Equal norms at critical ordinary equality identify the cyclic orbit
up to signs and coordinate permutation. -/
theorem endpoint_equal_row_norm_cyclic {p R : ℝ} (hp : 2<p)
    (critical : (3/2:ℝ)^p=3) (hR : 0<R) (P : PairSignMatrix)
    (rows : ∀ i, lpNorm p (pairOrbitRow P i)=R) (total : lpNorm p (pairOrbitTotal P)=R)
    (equality : (∑ i, lpNorm p (P i))=4*R) :
    ∃ c : Equiv.Perm (Fin 3), ∃ s : Fin 3→Bool, ∀ i j,
      transform (Equiv.refl _) c s (pairOrbitRow P) i j = if i=j then -(2*R/3) else 2*R/3 := by
  classical
  obtain ⟨orthogonal,lengths⟩ := endpoint_equal_row_norm_pair_rigidity hp critical hR P rows total equality
  have hp₀ : 0<p := by linarith only [hp]
  have exists_coordinate (i : Fin 3) : ∃ k, P i k≠0 := by
    by_contra! zero
    have all_zero : P i=0 := funext zero
    have length := lengths i
    rw [all_zero,lpNorm_zero hp₀] at length
    linarith only [length,hR]
  choose pos nonzero using exists_coordinate
  have disjoint (i k j : Fin 3) (different : i≠k) (h : P k j≠0) : P i j=0 := by
    by_contra also
    apply orthogonal j
    fin_cases i <;> fin_cases k
    · exact (different rfl).elim
    · exact Or.inl ⟨also,h⟩
    · exact Or.inr (Or.inl ⟨also,h⟩)
    · exact Or.inl ⟨h,also⟩
    · exact (different rfl).elim
    · exact Or.inr (Or.inr ⟨also,h⟩)
    · exact Or.inr (Or.inl ⟨h,also⟩)
    · exact Or.inr (Or.inr ⟨h,also⟩)
    · exact (different rfl).elim
  have injective : Function.Injective pos := by
    intro i k same
    by_contra different
    have h := nonzero k
    rw [← same] at h
    exact nonzero i (disjoint i k (pos i) different h)
  let c := Equiv.ofBijective pos injective.bijective_of_finite
  have primary (j : Fin 3) : P j (c j)≠0 := nonzero j
  have off (i j : Fin 3) (different : i≠j) : P i (c j)=0 := disjoint i j (c j) different (primary j)
  let s (j : Fin 3) := decide (0≤P j (c j))
  have magnitude (i : Fin 3) : |P i (c i)|=4*R/3 := by
    have form : P i=(P i (c i))•Pi.single (c i) (1:ℝ) := by
      ext j
      by_cases eq : j=c i
      · simp [eq,Pi.smul_apply,smul_eq_mul]
      · have distinct : i≠c.symm j := fun h => eq (by rw [h,c.apply_symm_apply])
        have vanishing := off i (c.symm j) distinct
        rw [c.apply_symm_apply] at vanishing
        simp [vanishing,Pi.smul_apply,smul_eq_mul,Pi.single_eq_of_ne eq]
    have len := lengths i
    conv_lhs at len => rw [form,lpNorm_smul hp₀,localReplay97_pair_axis_norm hp₀,mul_one]
    exact len
  have sign_magnitude (i : Fin 3) : signValue (s i)*P i (c i)=4*R/3 := by
    rw [← magnitude i]
    by_cases nonnegative : 0≤P i (c i)
    · simp [s,nonnegative,signValue,abs_of_nonneg nonnegative]
    · simp [s,nonnegative,signValue,abs_of_neg (lt_of_not_ge nonnegative)]
  have half_total (j : Fin 3) : pairOrbitTotal P (c j)=(1/2:ℝ)*P j (c j) := by
    have pick : (∑ i, P i (c j))=P j (c j) := by
      rw [Finset.sum_eq_single j]
      · intro i _ different
        exact off i j different
      · simp
    simpa only [pairOrbitTotal,Fin.sum_univ_three,Pi.smul_apply,Pi.add_apply,smul_eq_mul] using
      congrArg (fun x : ℝ => (1/2:ℝ)*x) pick
  refine ⟨c,s,?_⟩
  intro i j
  simp only [transform,Equiv.refl_apply,pairOrbitRow,Pi.sub_apply,half_total]
  by_cases eq : i=j
  · subst i
    rw [if_pos rfl]
    nlinarith only [sign_magnitude j]
  · rw [if_neg eq,off i j eq,sub_zero]
    nlinarith only [sign_magnitude j]

private theorem localReplay97_critical_power_activation : (3/2:ℝ)^criticalP=3 := by
  have log_ne := (Real.log_pos (by norm_num : (1:ℝ)<3/2)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3/2),criticalP,
    show Real.log (3/2)*(Real.log 3/Real.log (3/2))=Real.log 3 by field_simp [log_ne],
    Real.exp_log (by norm_num : (0:ℝ)<3)]

/-- The four zero-sum rows associated to the three prescribed pair vectors. -/
noncomputable def endpointFourRows (P : PairSignMatrix) : Fin 4→Fin 3→ℝ :=
  ![-pairOrbitTotal P,pairOrbitRow P 0,pairOrbitRow P 1,pairOrbitRow P 2]

/-- An endpoint equality whose four normalized row norms lie in the
near-uniform ball belongs to the cyclic orbit. -/
theorem endpoint_uniform_ball_equality_cyclic (P : PairSignMatrix) {S : ℝ} (hS : 0<S)
    (mass : (∑ i, lpNorm criticalP (endpointFourRows P i))=S)
    (pair_equality : pairOrbitMass criticalP P=S)
    (near : (∑ i, (lpNorm criticalP (endpointFourRows P i)/S-1/4)^2)≤(13/200:ℝ)^2) :
    ∃ c : Equiv.Perm (Fin 3), ∃ s : Fin 3→Bool, ∀ i j,
      transform (Equiv.refl _) c s (pairOrbitRow P) i j = if i=j then -(S/6) else S/6 := by
  let F := endpointFourRows P
  let w (i : Fin 4) := lpNorm criticalP (F i)/S
  have weight (i : Fin 4) : lpNorm criticalP (F i)=S*w i := by
    dsimp only [w]
    field_simp [hS.ne']
  have w₀ (i : Fin 4) : 0≤w i := div_nonneg (lpNorm_nonneg _ _) hS.le
  have w_sum : (∑ i,w i)=1 := by
    simp only [w,← Finset.sum_div,mass,F]
    exact div_self hS.ne'
  have closed (j : Fin 3) : F 0 j+F 1 j+F 2 j+F 3 j=0 := by
    change -pairOrbitTotal P j+(pairOrbitTotal P j-P 0 j)+(pairOrbitTotal P j-P 1 j)+
      (pairOrbitTotal P j-P 2 j)=0
    change -(1/2*(P 0 j+P 1 j+P 2 j))+(1/2*(P 0 j+P 1 j+P 2 j)-P 0 j)+
      (1/2*(P 0 j+P 1 j+P 2 j)-P 1 j)+(1/2*(P 0 j+P 1 j+P 2 j)-P 2 j)=0
    ring
  have p₀ : F 0+F 1= -P 0 := by
    ext j
    change -pairOrbitTotal P j+(pairOrbitTotal P j-P 0 j)= -P 0 j
    ring
  have p₁ : F 0+F 2= -P 1 := by
    ext j
    change -pairOrbitTotal P j+(pairOrbitTotal P j-P 1 j)= -P 1 j
    ring
  have p₂ : F 0+F 3= -P 2 := by
    ext j
    change -pairOrbitTotal P j+(pairOrbitTotal P j-P 2 j)= -P 2 j
    ring
  have Dzero : (∑ i,(w i-1/4)^2)=0 := by
    have nonnegative : 0≤(∑ i,(w i-1/4)^2) := Finset.sum_nonneg fun i _ => sq_nonneg _
    by_contra! positive
    have open_ball : 0<(∑ i,(w i-1/4)^2) := lt_of_le_of_ne nonnegative (Ne.symm positive)
    have strict := critical_pair_norm_sum_lt_of_uniform_ball F closed w S hS w_sum w₀ weight near open_ball
    rw [p₀,p₁,p₂,lpNorm_neg,lpNorm_neg,lpNorm_neg] at strict
    have strict_mass : pairOrbitMass criticalP P<S := by
      simpa only [pairOrbitMass,Fin.sum_univ_three] using strict
    exact (lt_irrefl _) (by rwa [pair_equality] at strict_mass)
  have uniform (i : Fin 4) : w i=1/4 := by
    have square := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j-1/4))).mp
      Dzero i (Finset.mem_univ i)
    linarith only [sq_eq_zero_iff.mp square]
  have uniform_norm (i : Fin 4) : lpNorm criticalP (F i)=S/4 := by
    rw [weight,uniform]
    ring
  have pr : 2<criticalP := by
    unfold criticalP
    linarith only [ordinaryAnchor27095_lt_activation]
  have row_norm (i : Fin 3) : lpNorm criticalP (pairOrbitRow P i)=S/4 := by
    fin_cases i
    · exact uniform_norm 1
    · exact uniform_norm 2
    · exact uniform_norm 3
  have total_norm : lpNorm criticalP (pairOrbitTotal P)=S/4 := by
    have norm := uniform_norm 0
    change lpNorm criticalP (-pairOrbitTotal P)=S/4 at norm
    simpa only [lpNorm_neg] using norm
  have pair_norm : (∑ i,lpNorm criticalP (P i))=4*(S/4) := by
    change pairOrbitMass criticalP P=_
    rw [pair_equality]
    ring
  simpa only [show 2*(S/4)/3=S/6 by ring] using endpoint_equal_row_norm_cyclic pr
    localReplay97_critical_power_activation (div_pos hS (by norm_num)) P row_norm total_norm pair_norm

open HlawkaSchatten.DiagonalCutoff6

noncomputable def endpointFourMass (p : ℝ) (P : PairSignMatrix) : ℝ :=
  ∑ i, lpNorm p (endpointFourRows P i)

noncomputable def endpointWeightDeviation (p : ℝ) (P : PairSignMatrix) : ℝ :=
  ∑ i, (lpNorm p (endpointFourRows P i)/endpointFourMass p P-1/4)^2

theorem endpoint_ordinary_deficit_eq_four_mass (p : ℝ) (P : PairSignMatrix) :
    tripleDeficit p 1 (pairOrbitRow P)=endpointFourMass p P-pairOrbitMass p P := by
  have left := pairOrbit_pair_eq P 0
  have middle := pairOrbit_pair_eq P 1
  have right := pairOrbit_pair_eq P 2
  have sum := pairOrbit_total_eq P
  rw [pair0] at left
  rw [pair1] at middle
  rw [pair2] at right
  rw [total_eq] at sum
  unfold tripleDeficit hlawkaDeficit endpointFourMass pairOrbitMass
  rw [Fin.sum_univ_four,Fin.sum_univ_three,sum,left,middle,right]
  change (2*1-1)*(lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+
      lpNorm p (pairOrbitRow P 2))+lpNorm p (pairOrbitTotal P)-
      1*(lpNorm p (P 2)+lpNorm p (P 1)+lpNorm p (P 0))=
    lpNorm p (-pairOrbitTotal P)+lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+
      lpNorm p (pairOrbitRow P 2)-(lpNorm p (P 0)+lpNorm p (P 1)+lpNorm p (P 2))
  rw [lpNorm_neg]
  ring

end HlawkaSchatten.MiddlePrimal
end

section
namespace HlawkaSchatten.MiddlePrimal

open Filter HlawkaSchatten.DiagonalConstruction
open scoped Topology

theorem tendsto_variable_lpNorm {α : Type*} {l : Filter α} {p : α→ℝ} {p₀ : ℝ}
    {v : α→Fin 3→ℝ} {V : Fin 3→ℝ} (p₀pos : 0<p₀)
    (hp : Tendsto p l (𝓝 p₀)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun n => lpNorm (p n) (v n)) l (𝓝 (lpNorm p₀ V)) := by
  apply (tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.1 hv i).norm.rpow hp (Or.inr p₀pos))).rpow
    (tendsto_const_nhds.div hp p₀pos.ne') (Or.inr (one_div_pos.mpr p₀pos))

end HlawkaSchatten.MiddlePrimal
end

section
open Set Filter HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold
open scoped BigOperators Topology

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem localReplay122_activation_pair_coordinate_bound {p : ℝ} (hp : 1≤p) (P : PairSignMatrix)
    (mass : (∑ i, lpNorm p (pairOrbitRow P i))=3) (i j : Fin 3) : |P i j|≤6 := by
  let X := pairOrbitRow P
  have mass3 := mass
  rw [Fin.sum_univ_three] at mass3
  have row : lpNorm p (X i)≤3 := by
    have one_row := Finset.single_le_sum (fun r (_ : r∈(Finset.univ : Finset (Fin 3))) =>
      lpNorm_nonneg p (X r)) (Finset.mem_univ i)
    exact one_row.trans_eq mass
  have total_bound : lpNorm p (pairOrbitTotal P)≤3 := by
    rw [← pairOrbit_total_eq P,total_eq]
    exact (lpNorm_add hp (X 0+X 1) (X 2)).trans
      (by linarith only [lpNorm_add hp (X 0) (X 1),mass3])
  have representation : P i=pairOrbitTotal P-X i := by
    change P i=pairOrbitTotal P-pairOrbitRow P i
    rw [pairOrbitRow,sub_sub_cancel]
  have pairNorm := lpNorm_add hp (pairOrbitTotal P) (-X i)
  rw [lpNorm_neg,← sub_eq_add_neg,← representation] at pairNorm
  have coord := norm_apply_le_lpNorm hp (P i) j
  rw [Real.norm_eq_abs] at coord
  linarith only [coord,pairNorm,row,total_bound]

private theorem localReplay122_tends_total {A : Type*} {l : Filter A} {Q : A→PairSignMatrix} {P : PairSignMatrix}
    (limit : Tendsto Q l (𝓝 P)) :
    Tendsto (fun n => pairOrbitTotal (Q n)) l (𝓝 (pairOrbitTotal P)) := by
  have c (i : Fin 3) := tendsto_pi_nhds.1 limit i
  exact (((c 0).add (c 1)).add (c 2)).const_smul (1/2:ℝ)

private theorem localReplay122_tends_row {A : Type*} {l : Filter A} {Q : A→PairSignMatrix} {P : PairSignMatrix}
    (limit : Tendsto Q l (𝓝 P)) (i : Fin 3) :
    Tendsto (fun n => pairOrbitRow (Q n) i) l (𝓝 (pairOrbitRow P i)) :=
  (localReplay122_tends_total limit).sub (tendsto_pi_nhds.1 limit i)

private theorem localReplay122_tends_four_rows {A : Type*} {l : Filter A} {Q : A→PairSignMatrix} {P : PairSignMatrix}
    (limit : Tendsto Q l (𝓝 P)) (i : Fin 4) :
    Tendsto (fun n => endpointFourRows (Q n) i) l (𝓝 (endpointFourRows P i)) := by
  fin_cases i
  · exact (localReplay122_tends_total limit).neg
  · exact localReplay122_tends_row limit 0
  · exact localReplay122_tends_row limit 1
  · exact localReplay122_tends_row limit 2

private theorem localReplay122_exact_cyclic_in_limit_neighborhood {A : Type*} {l : Filter A}
    {Y : A→PairSignMatrix} {Z : PairSignMatrix} (lim : Tendsto Y l (𝓝 Z))
    {m : ℝ} (hm : 0<m) (shape : ∀ i j, Z i j=if i=j then -m else m) :
    ∀ᶠ n in l, RelativeCyclicBox 1 (79/100) (120787/100000) (39/50) (61/50) (Y n) := by
  have value (i j : Fin 3) : Tendsto (fun n => Y n i j) l (𝓝 (Z i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim i) j
  have average : Tendsto (fun n => averageOffDiagonal (Y n)) l (𝓝 (averageOffDiagonal Z)) :=
    (((((value 0 1).add (value 0 2)).add (value 1 0)).add (value 1 2)).add
      (value 2 0) |>.add (value 2 1)).div_const 6
  have center : averageOffDiagonal Z=m := by
    unfold averageOffDiagonal
    rw [shape 0 1,shape 0 2,shape 1 0,shape 1 2,shape 2 0,shape 2 1]
    simp (config := {decide := true})
    ring
  rw [center] at average
  unfold RelativeCyclicBox
  apply eventually_all.2
  intro i
  apply eventually_all.2
  intro j
  have entry := value i j
  by_cases same : i=j
  · rw [shape i j,if_pos same] at entry
    have lower := (average.const_mul (-(120787/100000:ℝ))).eventually_lt entry (by linarith only [hm])
    have upper := entry.eventually_lt (average.const_mul (-(79/100:ℝ))) (by linarith only [hm])
    exact (lower.and upper).mono fun n h => by
      simpa only [if_pos same,one_mul] using (And.intro (le_of_lt h.1) (le_of_lt h.2))
  · rw [shape i j,if_neg same] at entry
    have lower := (average.const_mul (39/50)).eventually_lt entry (by linarith only [hm])
    have upper := entry.eventually_lt (average.const_mul (61/50)) (by linarith only [hm])
    exact (lower.and upper).mono fun n h => by
      simpa only [if_neg same,one_mul] using (And.intro (le_of_lt h.1) (le_of_lt h.2))

/-- Just above the ordinary endpoint, ordinary equality and failure are
confined to the cyclic neighborhood whenever the four row weights are near uniform. -/
theorem ordinary_activation_near_uniform_exterior_positive
    (ordinary : HasHlawkaConstant (lpNorm criticalP : (Fin 3→ℝ)→ℝ) 1) :
    ∃ ε>0, ∀ {p : ℝ} (P : PairSignMatrix), criticalP≤p → p<criticalP+ε →
      (∑ i, lpNorm p (pairOrbitRow P i))=3 →
      endpointWeightDeviation p P≤(13/200:ℝ)^2 →
      (∀ (r c : Equiv.Perm (Fin 3)) (s : Fin 3→Bool),
        ¬RelativeCyclicBox 1 (79/100) (120787/100000) (39/50) (61/50) (transform r c s (pairOrbitRow P))) →
      pairOrbitMass p P<endpointFourMass p P := by
  classical
  by_contra! failure
  let ε (n : ℕ) := (1:ℝ)/(n+1)
  have εpos (n : ℕ) : 0<ε n := by dsimp only [ε]; positivity
  have εlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p P lo hi mass deviation outside adverse using fun n => failure (ε n) (εpos n)
  have hp₁ : 1<criticalP := by
    unfold criticalP
    linarith only [ordinaryAnchor27095_lt_activation]
  have hp₀ := zero_lt_one.trans hp₁
  have plim : Tendsto p atTop (𝓝 criticalP) := by
    have upper : Tendsto (fun n => criticalP+ε n) atTop (𝓝 criticalP) := by
      simpa only [add_zero] using εlim.const_add criticalP
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper lo (fun n => (hi n).le)
  have bounded (n : ℕ) : P n ∈ Icc (fun _ _ => (-6:ℝ)) (fun _ _ => (6:ℝ)) := by
    have bound (i j : Fin 3) := abs_le.mp (localReplay122_activation_pair_coordinate_bound (hp₁.le.trans (lo n))
      (P n) (mass n) i j)
    exact ⟨fun i j => (bound i j).1,fun i j => (bound i j).2⟩
  obtain ⟨P₀,_,φ,hφ,hP⟩ := isCompact_Icc.tendsto_subseq bounded
  have p_limit := plim.comp hφ.tendsto_atTop
  have four_coord (i : Fin 4) := tendsto_variable_lpNorm hp₀ p_limit (localReplay122_tends_four_rows hP i)
  have pair_coord (i : Fin 3) := tendsto_variable_lpNorm hp₀ p_limit (tendsto_pi_nhds.1 hP i)
  have four_limit : Tendsto (fun n => endpointFourMass (p (φ n)) (P (φ n))) atTop
      (𝓝 (endpointFourMass criticalP P₀)) := tendsto_finsetSum Finset.univ fun i _ => four_coord i
  have pair_limit : Tendsto (fun n => pairOrbitMass (p (φ n)) (P (φ n))) atTop
      (𝓝 (pairOrbitMass criticalP P₀)) := tendsto_finsetSum Finset.univ fun i _ => pair_coord i
  have row_limit (i : Fin 3) := tendsto_variable_lpNorm hp₀ p_limit (localReplay122_tends_row hP i)
  have limit_mass : (∑ i, lpNorm criticalP (pairOrbitRow P₀ i))=3 := by
    apply tendsto_nhds_unique (tendsto_finsetSum (f:=fun i n => lpNorm (p (φ n)) (pairOrbitRow (P (φ n)) i))
      Finset.univ fun i _ => row_limit i)
    simpa only [mass] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3:ℝ)) atTop (𝓝 3))
  set S := endpointFourMass criticalP P₀
  have Spos : 0<S := by
    rw [Fin.sum_univ_three] at limit_mass
    have formula : S=lpNorm criticalP (-pairOrbitTotal P₀)+lpNorm criticalP (pairOrbitRow P₀ 0)+
        lpNorm criticalP (pairOrbitRow P₀ 1)+lpNorm criticalP (pairOrbitRow P₀ 2) := by
      unfold S endpointFourMass
      rw [Fin.sum_univ_four]
      rfl
    linarith only [formula,limit_mass,lpNorm_nonneg criticalP (-pairOrbitTotal P₀)]
  have distance_limit : Tendsto (fun n => endpointWeightDeviation (p (φ n)) (P (φ n))) atTop
      (𝓝 (endpointWeightDeviation criticalP P₀)) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      (((four_coord i).div four_limit Spos.ne').sub_const (1/4)).pow 2
  have near₀ := le_of_tendsto distance_limit (Eventually.of_forall fun n => deviation (φ n))
  have reverse := le_of_tendsto_of_tendsto four_limit pair_limit (Eventually.of_forall fun n => adverse (φ n))
  have ordinary₀ : 0≤tripleDeficit criticalP 1 (pairOrbitRow P₀) := by
    change 0≤hlawkaDeficit criticalP 1 (pairOrbitRow P₀ 0) (pairOrbitRow P₀ 1) (pairOrbitRow P₀ 2)
    rw [hlawkaDeficit_eq]
    exact sub_nonneg.mpr (ordinary _ _ _)
  rw [endpoint_ordinary_deficit_eq_four_mass] at ordinary₀
  have equal := le_antisymm (sub_nonneg.mp ordinary₀) reverse
  obtain ⟨c,s,orbit⟩ := endpoint_uniform_ball_equality_cyclic P₀ Spos rfl equal near₀
  have transformed : Tendsto (fun n => transform (Equiv.refl _) c s (pairOrbitRow (P (φ n)))) atTop
      (𝓝 (transform (Equiv.refl _) c s (pairOrbitRow P₀))) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    exact (tendsto_pi_nhds.1 (localReplay122_tends_row hP i) (c j)).const_mul (signValue (s j))
  have eventually_inside := localReplay122_exact_cyclic_in_limit_neighborhood transformed (div_pos Spos (by norm_num)) orbit
  obtain ⟨n,inside⟩ := eventually_inside.exists
  exact outside (φ n) (Equiv.refl _) c s inside

end HlawkaSchatten.MiddlePrimal
end

theorem solution (ordinary : HasHlawkaConstant
      (lpNorm (Real.log 3/Real.log (3/2)) : (Fin 3→ℝ)→ℝ) 1) :
    let F (P : PairSignMatrix) : Fin 4→Fin 3→ℝ :=
      ![-pairOrbitTotal P,pairOrbitRow P 0,pairOrbitRow P 1,pairOrbitRow P 2]
    let S (p : ℝ) (P : PairSignMatrix) := ∑ i, lpNorm p (F P i)
    ∃ ε>0, ∀ {p : ℝ} (P : PairSignMatrix),
      Real.log 3/Real.log (3/2)≤p → p<Real.log 3/Real.log (3/2)+ε →
      (∑ i, lpNorm p (pairOrbitRow P i))=3 →
      (∑ i, (lpNorm p (F P i)/S p P-1/4)^2)≤(13/200:ℝ)^2 →
      (∀ (r c : Equiv.Perm (Fin 3)) (s : Fin 3→Bool),
        ¬RelativeCyclicBox 1 (79/100) (120787/100000) (39/50) (61/50) (transform r c s (pairOrbitRow P))) →
      pairOrbitMass p P<S p P := by
  exact ordinary_activation_near_uniform_exterior_positive ordinary

#print axioms solution
