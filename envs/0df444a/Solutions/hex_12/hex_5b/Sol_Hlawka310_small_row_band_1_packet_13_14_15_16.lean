-- Prove2me | solution 1 for Hlawka310.small_row_band_1_packet_13_14_15_16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:53:43.488127+00:00
-- url     : https://prove2.me/submissions/13d6c926-95b6-4e2f-b0a2-d1af9fc09345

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
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_40.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_box
import Theorems.hex_58.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s0
import Theorems.hex_86.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s1
import Theorems.hex_0c.hex_64.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s2
import Theorems.hex_f9.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s3
import Theorems.hex_6f.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s4
import Theorems.hex_5c.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s5
import Theorems.hex_da.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s6
import Theorems.hex_01.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s7
import Theorems.hex_4b.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s8
import Theorems.hex_ed.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s9
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]



/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)


/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]




/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)












end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6












end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6







end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4







end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]











end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4



















end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4






end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction













end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4








end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

private noncomputable def pairLength (q x y : ℝ) : ℝ := lpNorm q ![x,y]

private theorem pairLength_nonneg (q x y : ℝ) : 0≤pairLength q x y := lpNorm_nonneg q _

private theorem pairLength_power {q : ℝ} (hq : 0<q) (x y : ℝ) :
    (pairLength q x y)^q=|x|^q+|y|^q := by
  simpa [pairLength,Fin.sum_univ_two,Real.norm_eq_abs] using lpNorm_rpow hq (![x,y] : Fin 2 → ℝ)

private theorem root_power {q m : ℝ} (hq : 0<q) (hm : 0≤m) : (m^(1/q))^q=m := by
  rw [←Real.rpow_mul hm,one_div_mul_cancel hq.ne',Real.rpow_one]

private theorem pairLength_blend {q t : ℝ} (hq : 1≤q) (ht₀ : 0≤t) (ht₁ : t≤1)
    (x₀ x₁ y₀ y₁ : ℝ) :
    pairLength q ((1-t)*x₀+t*x₁) ((1-t)*y₀+t*y₁)≤
      (1-t)*pairLength q x₀ y₀+t*pairLength q x₁ y₁ := by
  have V : (1-t) • (![x₀,y₀] : Fin 2 → ℝ)+t • ![x₁,y₁]=
      ![(1-t)*x₀+t*x₁,(1-t)*y₀+t*y₁] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have H := (convexOn_lpNorm (ι := Fin 2) (E := ℝ) hq).2
    (Set.mem_univ ![x₀,y₀]) (Set.mem_univ ![x₁,y₁]) (sub_nonneg.mpr ht₁) ht₀ (by ring : 1-t+t=1)
  rw [V] at H
  exact H

private theorem pairLength_left_shift {q A c x y : ℝ} (hq : 1≤q) (hA₀ : 0≤A) (hA₁ : A≤1) :
    pairLength q (A*x) c≤pairLength q (A*y) c+|x-y| := by
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  have V : (![A*y,c] : Fin 2 → ℝ)+![A*(x-y),0]=![A*x,c] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  have H := lpNorm_add hq (![A*y,c] : Fin 2 → ℝ) ![A*(x-y),0]
  rw [V] at H
  have oneCoord : pairLength q (A*(x-y)) 0=|A*(x-y)| := by
    apply (Real.rpow_left_inj (pairLength_nonneg _ _ _) (abs_nonneg _) hq₀.ne').mp
    rw [pairLength_power hq₀,abs_zero,Real.zero_rpow hq₀.ne',add_zero]
  change pairLength q (A*x) c≤pairLength q (A*y) c+pairLength q (A*(x-y)) 0 at H
  rw [oneCoord,abs_mul,abs_of_nonneg hA₀] at H
  exact H.trans (add_le_add (le_refl _) (mul_le_of_le_one_left (abs_nonneg _) hA₁))

private theorem endpoint_same_sign_blend {l u z c t : ℝ}
    (hlz : l≤z) (hzu : z≤u) (hz : (1-t)*l+t*u=z)
    (hl : |l-c| < |l|) (hu : |u-c| < |u|) :
    (1-t)*|l|+t*|u|=|z| := by
  rcases le_or_gt 0 l with h | h
  · rw [abs_of_nonneg h,abs_of_nonneg (h.trans (hlz.trans hzu)),abs_of_nonneg (h.trans hlz)]
    exact hz
  · have hc : c<0 := by
      have H := (abs_lt.mp hl).1
      rw [abs_of_neg h] at H
      linarith only [H]
    have hu' : u<0 := by
      by_contra! ht
      have H := (abs_lt.mp hu).2
      rw [abs_of_nonneg ht] at H
      linarith only [hc,H]
    rw [abs_of_neg h,abs_of_neg hu',abs_of_neg (hzu.trans_lt hu')]
    linarith only [hz]

/-- The scalar directional error reaches its largest value at an endpoint. -/
theorem abs_power_minus_scaled_power_le_of_endpoints {q c n M l z u : ℝ}
    (hq : 1≤q) (hn : n≤1) (hlz : l≤z) (hzu : z≤u)
    (hl : |l-c|^q-n*|l|^q≤M) (hu : |u-c|^q-n*|u|^q≤M) :
    |z-c|^q-n*|z|^q≤M := by
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  rcases eq_or_lt_of_le (hlz.trans hzu) with he | he
  · have hz : z=l := le_antisymm (by simpa only [←he] using hzu) hlz
    simpa only [hz] using hl
  let t := (z-l)/(u-l)
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hlz) (sub_nonneg.mpr he.le)
  have ht₁ : t≤1 := (div_le_one (sub_pos.mpr he)).mpr (sub_le_sub_right hzu _)
  have hz : (1-t)*l+t*u=z := by dsimp [t]; field_simp [sub_ne_zero.mpr he.ne'] <;> ring
  have hzc : (1-t)*(l-c)+t*(u-c)=z-c := by linarith only [hz]
  rcases lt_or_ge n 0 with hn' | hn'
  · let A := (-n)^(1/q)
    let f (x : ℝ) := pairLength q (x-c) (A*x)
    have hA : 0≤A := Real.rpow_nonneg (neg_nonneg.mpr hn'.le) _
    have hPower (x : ℝ) : (f x)^q=|x-c|^q-n*|x|^q := by
      dsimp [f]
      rw [pairLength_power hq₀,abs_mul,abs_of_nonneg hA,Real.mul_rpow hA (abs_nonneg x),
        root_power hq₀ (neg_nonneg.mpr hn'.le)]
      ring
    have hM : 0≤M := by
      have H : 0≤(f l)^q := Real.rpow_nonneg (pairLength_nonneg q _ _) q
      rw [hPower] at H
      exact H.trans hl
    have bound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : f x≤M^(1/q) := by
      apply (Real.rpow_le_rpow_iff (pairLength_nonneg q _ _) (Real.rpow_nonneg hM _) hq₀).mp
      rw [hPower,root_power hq₀ hM]
      exact hx
    have blend := pairLength_blend hq ht₀ ht₁ (l-c) (u-c) (A*l) (A*u)
    rw [hzc,show (1-t)*(A*l)+t*(A*u)=A*z by rw [←hz]; ring] at blend
    have hz' : f z≤M^(1/q) := by
      have H := add_le_add (mul_le_mul_of_nonneg_left (bound l hl) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (bound u hu) ht₀)
      change f z≤(1-t)*f l+t*f u at blend
      linarith only [H,blend]
    have H := Real.rpow_le_rpow (pairLength_nonneg q _ _) hz' hq₀.le
    rwa [hPower,root_power hq₀ hM] at H
  let A := n^(1/q)
  have hA : 0≤A := Real.rpow_nonneg hn' _
  have hA₁ : A≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hn' hn (one_div_nonneg.mpr hq₀.le)
  have scale (x : ℝ) : (A*|x|)^q=n*|x|^q := by
    rw [Real.mul_rpow hA (abs_nonneg x),root_power hq₀ hn']
  rcases le_or_gt 0 M with hM | hM
  · let B := M^(1/q)
    let R (x : ℝ) := pairLength q (A*x) B
    have hB : 0≤B := Real.rpow_nonneg hM _
    have hPow (x : ℝ) : (R x)^q=n*|x|^q+M := by
      dsimp [R]
      rw [pairLength_power hq₀,abs_mul,abs_of_nonneg hA,abs_of_nonneg hB,scale,root_power hq₀ hM]
    have hBound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : |x-c|≤R x := by
      apply (Real.rpow_le_rpow_iff (abs_nonneg _) (pairLength_nonneg q _ _) hq₀).mp
      rw [hPow]
      linarith only [hx]
    have hlo := hBound l hl
    have hhi := hBound u hu
    have hZ : |z-c|≤R z := by
      rcases le_or_gt z c with h | h
      · have H := pairLength_left_shift (c:=B) (x:=l) (y:=z) hq hA hA₁
        change R l≤R z+|l-z| at H
        rw [abs_of_nonpos (sub_nonpos.mpr hlz)] at H
        rw [abs_of_nonpos (sub_nonpos.mpr (hlz.trans h))] at hlo
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [H,hlo]
      · have H := pairLength_left_shift (c:=B) (x:=u) (y:=z) hq hA hA₁
        change R u≤R z+|u-z| at H
        rw [abs_of_nonneg (sub_nonneg.mpr hzu)] at H
        rw [abs_of_nonneg (sub_nonneg.mpr (h.le.trans hzu))] at hhi
        rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
        linarith only [H,hhi]
    have H := Real.rpow_le_rpow (abs_nonneg _) hZ hq₀.le
    rw [hPow] at H
    linarith only [H]
  · let B := (-M)^(1/q)
    let f (x : ℝ) := pairLength q (x-c) B
    have hB : 0≤B := Real.rpow_nonneg (neg_nonneg.mpr hM.le) _
    have hPow (x : ℝ) : (f x)^q=|x-c|^q-M := by
      dsimp [f]
      rw [pairLength_power hq₀,abs_of_nonneg hB,root_power hq₀ (neg_nonneg.mpr hM.le)]
      ring
    have hStrict (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : |x-c| < |x| := by
      apply (Real.rpow_lt_rpow_iff (abs_nonneg _) (abs_nonneg _) hq₀).mp
      have H := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (abs_nonneg x) q)
      linarith only [hx,hM,H]
    have hSign := endpoint_same_sign_blend hlz hzu hz (hStrict l hl) (hStrict u hu)
    have hBound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : f x≤A*|x| := by
      apply (Real.rpow_le_rpow_iff (pairLength_nonneg _ _ _) (mul_nonneg hA (abs_nonneg _)) hq₀).mp
      rw [hPow,scale]
      linarith only [hx]
    have blend := pairLength_blend hq ht₀ ht₁ (l-c) (u-c) B B
    rw [hzc,show (1-t)*B+t*B=B by ring] at blend
    change f z≤(1-t)*f l+t*f u at blend
    have hz' : f z≤A*|z| := by
      have H := add_le_add (mul_le_mul_of_nonneg_left (hBound l hl) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (hBound u hu) ht₀)
      have eq : (1-t)*(A*|l|)+t*(A*|u|)=A*|z| := by rw [←hSign]; ring
      rw [eq] at H
      exact blend.trans H
    have H := Real.rpow_le_rpow (pairLength_nonneg _ _ _) hz' hq₀.le
    rw [hPow,scale] at H
    linarith only [H]


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem signedNormPower_mul (p a b : ℝ) :
    signedNormPower p (a*b)=signedNormPower p a*signedNormPower p b := by
  simp only [signedNormPower,abs_mul,Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]
  ring

theorem abs_signedNormPower {p : ℝ} (hp : 2<p) (x : ℝ) :
    |signedNormPower p x|=|x|^(p-1) := by
  by_cases hx : x=0
  · simp [signedNormPower,hx,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  unfold signedNormPower
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    _ = |x|^(p-2)*|x|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add (abs_pos.mpr hx)]; congr 1 <;> ring

theorem signedNormPower_of_nonneg {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    signedNormPower p x=x^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonneg : 0≤signedNormPower p x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx
  rwa [abs_of_nonneg nonneg,abs_of_nonneg hx] at H

theorem signedNormPower_of_nonpos {p x : ℝ} (hp : 2<p) (hx : x≤0) :
    signedNormPower p x= -(-x)^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonpos : signedNormPower p x≤0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hx
  rw [abs_of_nonpos nonpos,abs_of_nonpos hx] at H
  linarith only [H]

private theorem signedNormPower_abs_power {p q : ℝ} (hp : 2<p) (_hq : 0<q)
    (hConj : (p-1)*q=p) (x : ℝ) : |signedNormPower p x|^q=|x|^p := by
  rw [abs_signedNormPower hp,←Real.rpow_mul (abs_nonneg x),hConj]

theorem signedNormPower_mono {p : ℝ} (hp : 2≤p) : Monotone (signedNormPower p) := by
  intro x y hxy
  have ep : 0≤p-2 := sub_nonneg.mpr hp
  by_cases hx : 0≤x
  · have hy := hx.trans hxy
    simp only [signedNormPower,abs_of_nonneg hx,abs_of_nonneg hy]
    exact mul_le_mul (Real.rpow_le_rpow hx hxy ep) hxy hx (Real.rpow_nonneg hy _)
  by_cases hy : y≤0
  · have hx' : x≤0 := hxy.trans hy
    have H := mul_le_mul (Real.rpow_le_rpow (neg_nonneg.mpr hy) (neg_le_neg hxy) ep)
      (neg_le_neg hxy) (neg_nonneg.mpr hy) (Real.rpow_nonneg (neg_nonneg.mpr hx') (p-2))
    simp only [signedNormPower,abs_of_nonpos hx',abs_of_nonpos hy]
    linarith only [H]
  · have hx' := le_of_not_ge hx
    have hy' := le_of_not_ge hy
    unfold signedNormPower
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) _) hx').trans
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg y) _) hy')

def SmallRowMomentBound (p q k wy wz ww u v w : ℝ) : Prop :=
  |signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)|^q≤
    wy*|u|^p+wz*|v|^p+ww*|w|^p

private theorem SmallRowMomentBound.scale {p q k wy wz ww u v w : ℝ}
    (hp : 2<p) (hq : 0<q) (hConj : (p-1)*q=p)
    (h : SmallRowMomentBound p q k wy wz ww u v w) (t : ℝ) :
    SmallRowMomentBound p q k wy wz ww (t*u) (t*v) (t*w) := by
  unfold SmallRowMomentBound at h ⊢
  have factor : signedNormPower p (t*w)-k*(signedNormPower p (t*u)+signedNormPower p (t*v))=
      signedNormPower p t*(signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)) := by
    simp only [signedNormPower_mul]
    ring
  rw [factor,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),signedNormPower_abs_power hp hq hConj]
  simp only [abs_mul,Real.mul_rpow (abs_nonneg t) (abs_nonneg _)]
  have H := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg t) p)
  nlinarith only [H]

/-- Homogeneous scalar inequality recovered from the two signed unit-coordinate charts. -/
theorem small_row_moment_of_unit_rays {p q k wy wz ww a b : ℝ}
    (hp : 2<p) (hq : 0<q) (hConj : (p-1)*q=p)
    (first : ∀ t, |t|≤1 → SmallRowMomentBound p q k wy wz ww 1 t (a+b*t))
    (second : ∀ t, |t|≤1 → SmallRowMomentBound p q k wy wz ww t 1 (a*t+b))
    (u v : ℝ) : SmallRowMomentBound p q k wy wz ww u v (a*u+b*v) := by
  by_cases firstDom : |v|≤|u|
  · by_cases h0 : u=0
    · have h' : v=0 := abs_eq_zero.mp
        (le_antisymm (by simpa only [h0,abs_zero] using firstDom) (abs_nonneg _))
      subst u
      subst v
      simp [SmallRowMomentBound,signedNormPower,Real.zero_rpow hq.ne',
        Real.zero_rpow (by linarith only [hp] : p≠0)]
    let t := v/u
    have ht : |t|≤1 := by
      dsimp [t]
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr firstDom
    have hm : u*t=v := by dsimp [t]; field_simp [h0]
    have wEq : u*(a+b*t)=a*u+b*v := by rw [←hm]; ring
    simpa only [mul_one,hm,wEq] using (first t ht).scale hp hq hConj u
  · have hdom := le_of_not_ge firstDom
    have h0 : v≠0 := by
      intro hv
      rw [hv,abs_zero] at firstDom
      exact firstDom (abs_nonneg u)
    let t := u/v
    have ht : |t|≤1 := by
      dsimp [t]
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr hdom
    have hm : v*t=u := by dsimp [t]; field_simp [h0]
    have wEq : v*(a*t+b)=a*u+b*v := by rw [←hm]; ring
    simpa only [mul_one,hm,wEq] using (second t ht).scale hp hq hConj v

/-- Transfer the two extreme third-coordinate bounds to any intermediate value. -/
theorem small_row_moment_of_bracket {p q k wy wz ww u v w l r : ℝ}
    (hp : 2<p) (hq : 1≤q) (hConj : (p-1)*q=p) (hw : ww≤1)
    (hLo : l≤w) (hHi : w≤r)
    (hl : SmallRowMomentBound p q k wy wz ww u v l)
    (hr : SmallRowMomentBound p q k wy wz ww u v r) :
    SmallRowMomentBound p q k wy wz ww u v w := by
  let c := k*(signedNormPower p u+signedNormPower p v)
  let M := wy*|u|^p+wz*|v|^p
  have hq₀ := zero_lt_one.trans_le hq
  have endpoint (x : ℝ) (hx : SmallRowMomentBound p q k wy wz ww u v x) :
      |signedNormPower p x-c|^q-ww*|signedNormPower p x|^q≤M := by
    rw [signedNormPower_abs_power hp hq₀ hConj]
    unfold SmallRowMomentBound at hx
    dsimp only [c,M]
    linarith only [hx]
  have hm := signedNormPower_mono hp.le
  have H := abs_power_minus_scaled_power_le_of_endpoints hq hw (hm hLo) (hm hHi)
    (endpoint l hl) (endpoint r hr)
  rw [signedNormPower_abs_power hp hq₀ hConj] at H
  unfold SmallRowMomentBound
  dsimp only [c,M] at H
  linarith only [H]


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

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

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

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

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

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

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩


def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩


theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩






end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩



def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))


def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩





theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000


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




















end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩



end HlawkaSchatten.Threshold
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2000000

def signedPowerInterval (w : PowerRangeWitness) (I : RatInterval) : RatInterval :=
  ⟨if 0≤I.lo then w.lower.values.lo else -w.lower.values.hi,
    if 0≤I.hi then w.upper.values.hi else -w.upper.values.lo⟩

def SignedPowerValid (w : PowerRangeWitness) (I E : RatInterval) : Prop :=
  w.lower.Valid |I.lo| E.lo E.hi ∧ w.upper.Valid |I.hi| E.lo E.hi

instance (w : PowerRangeWitness) (I E : RatInterval) : Decidable (SignedPowerValid w I E) := by
  unfold SignedPowerValid
  infer_instance

theorem signedPowerInterval_sound {w : PowerRangeWitness} {I E : RatInterval} {p x : ℝ}
    (hp : 2<p) (hE : 0<E.lo) (he : E.Contains (p-1)) (hx : I.Contains x)
    (hv : SignedPowerValid w I E) : (signedPowerInterval w I).Contains (signedNormPower p x) := by
  have hMon := signedNormPower_mono hp.le
  obtain ⟨hLo,hHi⟩ := hv
  have a := PowerIntervalCertificate.sound hLo hE he.1 he.2
  have b := PowerIntervalCertificate.sound hHi hE he.1 he.2
  constructor
  · refine le_trans ?_ (hMon hx.1)
    by_cases sign : 0≤I.lo
    · have h : 0≤(I.lo:ℝ) := by exact_mod_cast sign
      simpa only [signedPowerInterval,if_pos sign,signedNormPower_of_nonneg hp h,abs_of_nonneg sign] using a.1
    · have h : (I.lo:ℝ)≤0 := by exact_mod_cast le_of_not_ge sign
      have A := neg_le_neg a.2
      simpa only [signedPowerInterval,if_neg sign,Rat.cast_neg,signedNormPower_of_nonpos hp h,
        abs_of_nonpos (le_of_not_ge sign)] using A
  · refine le_trans (hMon hx.2) ?_
    by_cases sign : 0≤I.hi
    · have h : 0≤(I.hi:ℝ) := by exact_mod_cast sign
      simpa only [signedPowerInterval,if_pos sign,signedNormPower_of_nonneg hp h,abs_of_nonneg sign] using b.2
    · have h : (I.hi:ℝ)≤0 := by exact_mod_cast le_of_not_ge sign
      have B := neg_le_neg b.1
      simpa only [signedPowerInterval,if_neg sign,Rat.cast_neg,signedNormPower_of_nonpos hp h,
        abs_of_nonpos (le_of_not_ge sign)] using B

structure SmallRowRayCell where
  p : RatInterval
  t : RatInterval
  a : ℚ
  b : ℚ
  wy : ℚ
  wz : ℚ
  ww : ℚ
  second : Bool


def SmallRowRayCell.slope (c : SmallRowRayCell) : RatInterval := c.p.sub (RatInterval.point 1)
def SmallRowRayCell.dual (c : SmallRowRayCell) : RatInterval := (RatInterval.point 1).add c.slope.reciprocal
def SmallRowRayCell.total (c : SmallRowRayCell) : RatInterval :=
  if c.second then (c.t.scale c.a).add (RatInterval.point c.b)
  else (RatInterval.point c.a).add (c.t.scale c.b)







end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure NormRatioTriangle where
  a : Fin 3 → ℚ
  b : Fin 3 → ℚ

def NormRatioTriangle.Contains (P : NormRatioTriangle) (a b : ℝ) : Prop :=
  ∃ weight : Fin 3 → ℝ, (∀ i,0≤weight i) ∧ (∑ i,weight i)=1 ∧
    a=∑ i,weight i*(P.a i:ℝ) ∧ b=∑ i,weight i*(P.b i:ℝ)

theorem NormRatioTriangle.projected_endpoints {P : NormRatioTriangle} {a b : ℝ}
    (h : P.Contains a b) (u v : ℝ) :
    ∃ lo hi : Fin 3, (P.a lo:ℝ)*u+P.b lo*v≤a*u+b*v ∧ a*u+b*v≤(P.a hi:ℝ)*u+P.b hi*v := by
  obtain ⟨w,hw,hs,ha,hb⟩ := h
  let f (i : Fin 3) : ℝ := (P.a i:ℝ)*u+P.b i*v
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hSum : a*u+b*v=∑ i,w i*f i := by
    rw [ha,hb,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    ring
  refine ⟨lo,hi,?_,?_⟩
  · change f lo≤a*u+b*v
    rw [hSum]
    have H := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlo i hi) (hw i)
    rwa [←Finset.sum_mul,hs,one_mul] at H
  · change a*u+b*v≤f hi
    rw [hSum]
    have H := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hhi i hi) (hw i)
    rwa [←Finset.sum_mul,hs,one_mul] at H

structure SmallRowTriangleParameters where
  exponents : RatInterval
  triangle : NormRatioTriangle
  wy : ℚ
  wz : ℚ
  ww : ℚ

def SmallRowTriangleParameters.cell (D : SmallRowTriangleParameters) (I : RatInterval) (second : Bool)
    (i : Fin 3) : SmallRowRayCell :=
  ⟨D.exponents,I,D.triangle.a i,D.triangle.b i,D.wy,D.wz,D.ww,second⟩

def smallRowRayHalf (I : RatInterval) (right : Bool) : RatInterval :=
  let mid := (I.lo+I.hi)/2
  if right then ⟨mid,I.hi⟩ else ⟨I.lo,mid⟩






def smallRowRayRoot : RatInterval := ⟨-1,1⟩



end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2700000

structure SmallRowFastWitness where
  totalSigned : PowerRangeWitness
  errorPower : PowerRangeWitness

def unsignedPowerFromSigned (w : PowerRangeWitness) (I : RatInterval) : RatInterval :=
  (signedPowerInterval w I).absolute.mul I.absolute

private theorem unsignedPowerFromSigned_sound {I : RatInterval} {w : PowerRangeWitness}
    {p x : ℝ} (hp : 2<p) (hx : I.Contains x)
    (hSigned : (signedPowerInterval w I).Contains (signedNormPower p x)) :
    (unsignedPowerFromSigned w I).Contains (|x|^p) := by
  have H := RatInterval.contains_mul (RatInterval.contains_absolute hSigned) (RatInterval.contains_absolute hx)
  rw [abs_signedNormPower hp] at H
  have power : |x|^(p-1)*|x|=|x|^p := by
    by_cases h : x=0
    · simp [h,Real.zero_rpow (show p≠0 by linarith only [hp])]
    · rw [←Real.rpow_add_one (abs_ne_zero.mpr h)]
      congr 1
      ring
  rwa [power] at H

def SmallRowRayCell.fastError (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : RatInterval :=
  (signedPowerInterval w.totalSigned c.total).sub
    (((RatInterval.point 1).add (signedPowerInterval line c.t)).scale (112769/100000))

def SmallRowRayCell.fastBudget (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : RatInterval :=
  let fixed := if c.second then c.wz else c.wy
  let varying := if c.second then c.wy else c.wz
  ((RatInterval.point fixed).add ((unsignedPowerFromSigned line c.t).scale varying)).add
    ((unsignedPowerFromSigned w.totalSigned c.total).scale c.ww)

def SmallRowRayCell.FastValid (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : Prop :=
  2<c.p.lo ∧ 0<c.slope.lo ∧ 0<c.dual.lo ∧ SignedPowerValid w.totalSigned c.total c.slope ∧
  w.errorPower.Valid (c.fastError line w).absolute c.dual ∧ w.errorPower.result.hi≤(c.fastBudget line w).lo

instance (c : SmallRowRayCell) (line : PowerRangeWitness) (w : SmallRowFastWitness) :
    Decidable (c.FastValid line w) := by
  unfold SmallRowRayCell.FastValid
  infer_instance

theorem SmallRowRayCell.fastSound {c : SmallRowRayCell} {line : PowerRangeWitness}
    {w : SmallRowFastWitness} {p t : ℝ}
    (valid : c.FastValid line w) (lineValid : SignedPowerValid line c.t c.slope)
    (hp : c.p.Contains p) (ht : c.t.Contains t) :
    if c.second then
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) c.wy c.wz c.ww t 1 (c.a*t+c.b)
    else
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) c.wy c.wz c.ww 1 t (c.a+c.b*t) := by
  obtain ⟨hP,hS,hQ,hTotalSigned,hErrorPower,check⟩ := valid
  let z := if c.second then (c.a:ℝ)*t+c.b else (c.a:ℝ)+c.b*t
  have hz : c.total.Contains z := by
    by_cases h : c.second
    · simpa only [SmallRowRayCell.total,z,if_pos h] using
        (RatInterval.contains_add (RatInterval.contains_scale ht c.a) (RatInterval.point_contains c.b))
    · simpa only [SmallRowRayCell.total,z,if_neg h] using
        (RatInterval.contains_add (RatInterval.point_contains c.a) (RatInterval.contains_scale ht c.b))
  have hp' : 2<p := (show (2:ℝ)<c.p.lo by exact_mod_cast hP).trans_le hp.1
  have hS' : c.slope.Contains (p-1) := by
    simpa only [SmallRowRayCell.slope,Rat.cast_one] using
      (RatInterval.contains_sub hp (RatInterval.point_contains (1:ℚ)))
  have hQ' : c.dual.Contains (1+1/(p-1)) := by
    simpa only [SmallRowRayCell.dual,Rat.cast_one] using
      (RatInterval.contains_add (RatInterval.point_contains (1:ℚ)) (RatInterval.contains_reciprocal hS' hS))
  have hT := signedPowerInterval_sound hp' hS hS' ht lineValid
  have hZ := signedPowerInterval_sound hp' hS hS' hz hTotalSigned
  have hError := RatInterval.contains_sub hZ
    (RatInterval.contains_scale (RatInterval.contains_add (RatInterval.point_contains (1:ℚ)) hT) (112769/100000))
  change (c.fastError line w).Contains _ at hError
  have hF := PowerRangeWitness.sound hErrorPower hQ (RatInterval.contains_absolute hError) hQ'
  have htPow := unsignedPowerFromSigned_sound hp' ht hT
  have hzPow := unsignedPowerFromSigned_sound hp' hz hZ
  let fixed := if c.second then c.wz else c.wy
  let varying := if c.second then c.wy else c.wz
  have hBudget := RatInterval.contains_add
    (RatInterval.contains_add (RatInterval.point_contains fixed) (RatInterval.contains_scale htPow varying))
    (RatInterval.contains_scale hzPow c.ww)
  change (c.fastBudget line w).Contains _ at hBudget
  have hCheck : (w.errorPower.result.hi:ℝ)≤(c.fastBudget line w).lo := by exact_mod_cast check
  have H := hF.2.trans (hCheck.trans hBudget.1)
  have hOne : signedNormPower p 1=1 := by rw [signedNormPower_of_nonneg hp' (by norm_num),Real.one_rpow]
  by_cases h : c.second <;>
    simp [SmallRowMomentBound,z,h,fixed,varying,hOne,add_comm] at H ⊢ <;> exact H

inductive SmallRowFastTree where
  | leaf (line : PowerRangeWitness) (witnesses : Fin 3 → SmallRowFastWitness)
  | split (left right : SmallRowFastTree)

def SmallRowFastTree.check (D : SmallRowTriangleParameters) (second : Bool) :
    SmallRowFastTree → RatInterval → Bool
  | .leaf line data,I => decide
      (SignedPowerValid line I ((D.cell I second 0).slope) ∧
        ∀ i : Fin 3,(D.cell I second i).FastValid line (data i))
  | .split left right,I =>
      left.check D second (smallRowRayHalf I false) && right.check D second (smallRowRayHalf I true)

theorem SmallRowFastTree.check_split {D : SmallRowTriangleParameters} {second : Bool} {I : RatInterval}
    {left right : SmallRowFastTree}
    (hL : left.check D second (smallRowRayHalf I false)=true)
    (hR : right.check D second (smallRowRayHalf I true)=true) :
    (SmallRowFastTree.split left right).check D second I=true :=
  Bool.and_eq_true_iff.mpr ⟨hL,hR⟩

private theorem small_row_ray_half_covers {I : RatInterval} {t : ℝ} (h : I.Contains t) :
    (smallRowRayHalf I false).Contains t ∨ (smallRowRayHalf I true).Contains t := by
  rcases le_or_gt t (((I.lo+I.hi)/2:ℚ):ℝ) with hM | hM
  · exact Or.inl ⟨h.1,hM⟩
  · exact Or.inr ⟨hM.le,h.2⟩

theorem SmallRowFastTree.sound (D : SmallRowTriangleParameters) (second : Bool) (tree : SmallRowFastTree)
    {I : RatInterval} {p t : ℝ} (checked : tree.check D second I=true)
    (hp : D.exponents.Contains p) (ht : I.Contains t) (i : Fin 3) :
    if second then
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww t 1 (D.triangle.a i*t+D.triangle.b i)
    else
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww 1 t (D.triangle.a i+D.triangle.b i*t) := by
  induction tree generalizing I with
  | leaf line data =>
    have H : SignedPowerValid line I ((D.cell I second 0).slope) ∧
        ∀ j : Fin 3,(D.cell I second j).FastValid line (data j) := of_decide_eq_true checked
    exact SmallRowRayCell.fastSound (H.2 i) H.1 hp ht
  | split left right ihL ihR =>
    have h := Bool.and_eq_true_iff.mp checked
    rcases small_row_ray_half_covers ht with L | R
    · exact ihL h.1 L
    · exact ihR h.2 R

theorem small_row_triangle_of_fast_trees {D : SmallRowTriangleParameters} (first second : SmallRowFastTree)
    (firstChecked : first.check D false smallRowRayRoot=true)
    (secondChecked : second.check D true smallRowRayRoot=true) (hw : D.ww≤1)
    {p a b : ℝ} (hp : D.exponents.Contains p) (hp' : 2<p) (hAB : D.triangle.Contains a b) (u v : ℝ) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww u v (a*u+b*v) := by
  have hp₁ : 0<p-1 := by linarith only [hp']
  have qOne : (1:ℝ)≤1+1/(p-1) := le_add_of_nonneg_right (one_div_nonneg.mpr hp₁.le)
  have hConj : (p-1)*(1+1/(p-1))=p := by
    field_simp [show p-1≠0 by linarith only [hp']]
    ring
  have bound (i : Fin 3) : SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      D.wy D.wz D.ww u v ((D.triangle.a i:ℝ)*u+D.triangle.b i*v) := by
    apply small_row_moment_of_unit_rays hp' (zero_lt_one.trans_le qOne) hConj
    · intro t ht
      have ht' : smallRowRayRoot.Contains t := by simpa [smallRowRayRoot,RatInterval.Contains,abs_le] using ht
      exact first.sound D false firstChecked hp ht' i
    · intro t ht
      have ht' : smallRowRayRoot.Contains t := by simpa [smallRowRayRoot,RatInterval.Contains,abs_le] using ht
      exact second.sound D true secondChecked hp ht' i
  obtain ⟨lo,hi,low,high⟩ := NormRatioTriangle.projected_endpoints hAB u v
  exact small_row_moment_of_bracket hp' qOne hConj (by exact_mod_cast hw) low high (bound lo) (bound hi)


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7579941273129/8000000000000:ℚ),(5525813273129/8000000000000:ℚ),(-233731/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444)⟩,⟨powerIntervalFromScaled (758526319077190937/1000000000000000000:ℚ) (6654029295438,6658141774422), powerIntervalFromScaled (470623195210960959/500000000000000000:ℚ) (9146194737705,9147432872906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437), powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586)⟩,⟨powerIntervalFromScaled (800042487562990937/1000000000000000000:ℚ) (7197721962217,7201312553884), powerIntervalFromScaled (480864036589110959/500000000000000000:ℚ) (9441047985881,9441871644901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374)⟩,⟨powerIntervalFromScaled (629293350984190937/1000000000000000000:ℚ) (5052692624158,5057926921112), powerIntervalFromScaled (419971361822160959/500000000000000000:ℚ) (7733018388457,7736034279215)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486)⟩,⟨powerIntervalFromScaled (167228028411552283/200000000000000000:ℚ) (7681473059488,7684546796654), powerIntervalFromScaled (57819115588551839/62500000000000000:ℚ) (8915966060254,8917517841186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586), powerIntervalFromScaled (1401204777/4282912000:ℚ) (936044317649,946561391916)⟩,⟨powerIntervalFromScaled (178134265722952283/200000000000000000:ℚ) (8431151445030,8433333961705), powerIntervalFromScaled (60396084999376839/62500000000000000:ℚ) (9507816562703,9508544412345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063)⟩,⟨powerIntervalFromScaled (139065297520012283/200000000000000000:ℚ) (5853245274620,5858002003506), powerIntervalFromScaled (49771999933351839/62500000000000000:ℚ) (7148837769240,7152477903216)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075)⟩,⟨powerIntervalFromScaled (858335558508123191/1000000000000000000:ℚ) (7983897891412,7986624864971), powerIntervalFromScaled (903235277057789277/1000000000000000000:ℚ) (8607032567606,8608991023238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (936044317649,946561391916), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1096041681748,1107531757257)⟩,⟨powerIntervalFromScaled (920036936289923191/1000000000000000000:ℚ) (8844053465325,8845701379595), powerIntervalFromScaled (957479019814889277/1000000000000000000:ℚ) (9379631812577,9380542969206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548)⟩,⟨powerIntervalFromScaled (712272579060823191/1000000000000000000:ℚ) (6064713830683,6069315693511), powerIntervalFromScaled (762778835496289277/1000000000000000000:ℚ) (6709086480204,6713149085080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785)⟩,⟨powerIntervalFromScaled (852603954653658883/1000000000000000000:ℚ) (7905442389586,7908261015264), powerIntervalFromScaled (35879475223777879/40000000000000000:ℚ) (8519416111788,8521486872599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1096041681748,1107531757257), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345)⟩,⟨powerIntervalFromScaled (921920697897658883/1000000000000000000:ℚ) (8870756496229,8872368816668), powerIntervalFromScaled (38336267719769879/40000000000000000:ℚ) (9393029478372,9393921599588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548), powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242)⟩,⟨powerIntervalFromScaled (701661227507958883/1000000000000000000:ℚ) (5932013263873,5936713639448), powerIntervalFromScaled (30048628420457879/40000000000000000:ℚ) (6559720797426,6563917099536)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2227574618098,2243409339975)⟩,⟨powerIntervalFromScaled (33713473497552441/40000000000000000:ℚ) (7772323329435,7775294760502), powerIntervalFromScaled (443367678865210369/500000000000000000:ℚ) (8376292954665,8378544225734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1456316861245,1469612319894)⟩,⟨powerIntervalFromScaled (36808661577876441/40000000000000000:ℚ) (8846598291278,8848242818678), powerIntervalFromScaled (477890811012510369/500000000000000000:ℚ) (9355133534903,9356079423716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242), powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432)⟩,⟨powerIntervalFromScaled (27495598231724441/40000000000000000:ℚ) (5755039275001,5759864011045), powerIntervalFromScaled (368008446643260369/500000000000000000:ℚ) (6365044195537,6369406997619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2227574618098,2243409339975), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969)⟩,⟨powerIntervalFromScaled (8290511884230507/10000000000000000:ℚ) (7585676302588,7588856152392), powerIntervalFromScaled (436251064588684951/500000000000000000:ℚ) (8178878270724,8181372433290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1456316861245,1469612319894), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599)⟩,⟨powerIntervalFromScaled (9149437713600507/10000000000000000:ℚ) (8771985687603,8773729054083), powerIntervalFromScaled (474813952431334951/500000000000000000:ℚ) (9266490845399,9267561592775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482)⟩,⟨powerIntervalFromScaled (6694813201717507/10000000000000000:ℚ) (5535413366391,5540380933781), powerIntervalFromScaled (358605192161734951/500000000000000000:ℚ) (6126784720935,6131338987722)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930)⟩,⟨powerIntervalFromScaled (389491053054565363/500000000000000000:ℚ) (6920200941221,6924066008462), powerIntervalFromScaled (86261887750663667/100000000000000000:ℚ) (8042691353682,8045348878205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410)⟩,⟨powerIntervalFromScaled (441629556880565363/500000000000000000:ℚ) (8327937875311,8330249298840), powerIntervalFromScaled (94827980212503667/100000000000000000:ℚ) (9247108041609,9248205920138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554)⟩,⟨powerIntervalFromScaled (306165093473365363/500000000000000000:ℚ) (4853231539446,4858555996480), powerIntervalFromScaled (70313396792683667/100000000000000000:ℚ) (5950374192804,5955061203739)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (406840176119912769/500000000000000000:ℚ) (7379295229270,7382697425610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (458894169442962769/500000000000000000:ℚ) (8812212660933,8813902857775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (323485914248062769/500000000000000000:ℚ) (5263293442344,5268419594425)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592)⟩,⟨powerIntervalFromScaled (348366930301/1250000000000:ℚ) (1521086386949,1525437148517), powerIntervalFromScaled (29062007141855559/40000000000000000:ℚ) (6244745157750,6249206353623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553)⟩,⟨powerIntervalFromScaled (5321391343447/10000000000000:ℚ) (3946202082651,3951771292607), powerIntervalFromScaled (34924948019339559/40000000000000000:ℚ) (8187467801512,8189951544804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632)⟩,⟨powerIntervalFromScaled (64831688273/625000000000:ℚ) (354415474494,356215366735), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (540577989147209063/1000000000000000000:ℚ) (4038786959959,4044344576072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (8794888437166121/40000000000000000:ℚ) (1072513416787,1076151302604), powerIntervalFromScaled (794826183210809063/1000000000000000000:ℚ) (7128658144179,7132318581956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (365071076491709063/1000000000000000000:ℚ) (2264505412968,2269612340603)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16604380683344,16644332811796)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (277321678246442591/1000000000000000000:ℚ) (1510063146739,1514399084663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725)⟩,⟨powerIntervalFromScaled (196946487660657409/1000000000000000000:ℚ) (911834723011,915152849380), powerIntervalFromScaled (578652953130307793/1000000000000000000:ℚ) (4464986519307,4470450338624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (398728622836042591/1000000000000000000:ℚ) (2578843585493,2584149896212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16604380683344,16644332811796), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (114262601435697319/250000000000000000:ℚ) (3153622048318,3159146789345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725), powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658)⟩,⟨powerIntervalFromScaled (26633306731602681/250000000000000000:ℚ) (368618848505,370468792934), powerIntervalFromScaled (553068492195762537/1000000000000000000:ℚ) (4177083834259,4182618159405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937)⟩,⟨powerIntervalFromScaled (38705387841637463/1000000000000000000:ℚ) (82883633324,83488348198), powerIntervalFromScaled (136403963675372319/250000000000000000:ℚ) (4094386803527,4099935905563)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21737198990498,21817335108140)⟩,⟨powerIntervalFromScaled (27843886413917607/200000000000000000:ℚ) (546852757620,549268503748), powerIntervalFromScaled (441242309989643423/1000000000000000000:ℚ) (2994178546897,2999659996602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965)⟩,⟨powerIntervalFromScaled (170040408027856577/1000000000000000000:ℚ) (734319236763,737233453335), powerIntervalFromScaled (84057149893422393/200000000000000000:ℚ) (2786954085715,2792359904721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153)⟩,⟨powerIntervalFromScaled (45414024480157607/200000000000000000:ℚ) (1124663369939,1128396883598), powerIntervalFromScaled (510546967990943423/1000000000000000000:ℚ) (3712478915854,3718062557104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21737198990498,21817335108140), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801)⟩,⟨powerIntervalFromScaled (97615694047139277/500000000000000000:ℚ) (900154889866,903448179084), powerIntervalFromScaled (516825268577964279/1000000000000000000:ℚ) (3779964238887,3785545944794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219)⟩,⟨powerIntervalFromScaled (144196537980235721/1000000000000000000:ℚ) (575910807504,578409497358), powerIntervalFromScaled (205688879996910723/500000000000000000:ℚ) (2700328175686,2705695544809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153), powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639)⟩,⟨powerIntervalFromScaled (131975341937639277/500000000000000000:ℚ) (1403986646346,1408173553848), powerIntervalFromScaled (564957362661764279/1000000000000000000:ℚ) (4310102076484,4315607444821)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24577191785135,24682157668588)⟩,⟨powerIntervalFromScaled (15856975462685769/50000000000000000:ℚ) (1840246956024,1844977528391), powerIntervalFromScaled (49086258082738253/100000000000000000:ℚ) (3503446070175,3509023743680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054)⟩,⟨powerIntervalFromScaled (19579657962601747/100000000000000000:ℚ) (903998495862,907299983787), powerIntervalFromScaled (16928448529519231/50000000000000000:ℚ) (2026427693046,2031339916486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819)⟩,⟨powerIntervalFromScaled (18242382295865769/50000000000000000:ℚ) (2262462953362,2267568378244), powerIntervalFromScaled (52768737855048253/100000000000000000:ℚ) (3897639663309,3903213642153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24577191785135,24682157668588), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088)⟩,⟨powerIntervalFromScaled (345906766279016383/1000000000000000000:ℚ) (2091492159696,2096461612232), powerIntervalFromScaled (131223190907259343/250000000000000000:ℚ) (3867253280082,3872829776900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454)⟩,⟨powerIntervalFromScaled (46979271608590657/250000000000000000:ℚ) (850892028955,854077989665), powerIntervalFromScaled (335102157934083617/1000000000000000000:ℚ) (1995918179112,2000802480997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329)⟩,⟨powerIntervalFromScaled (382400718089016383/1000000000000000000:ℚ) (2424712563378,2429928849369), powerIntervalFromScaled (137481868088284343/250000000000000000:ℚ) (4142165184829,4147706055199)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26572659517611,26696022718023)⟩,⟨powerIntervalFromScaled (187078632332570211/500000000000000000:ℚ) (2348065417868,2353231456421), powerIntervalFromScaled (558424792708964861/1000000000000000000:ℚ) (4236846643361,4242368741355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364)⟩,⟨powerIntervalFromScaled (181050158656935139/1000000000000000000:ℚ) (805461596381,808544739409), powerIntervalFromScaled (166326966594829789/500000000000000000:ℚ) (1974462551080,1979326793912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424)⟩,⟨powerIntervalFromScaled (199481360999270211/500000000000000000:ℚ) (2581075542342,2586383051936), powerIntervalFromScaled (571185073749064861/1000000000000000000:ℚ) (4380313707917,4385801269308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26572659517611,26696022718023), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (200942975880437231/500000000000000000:ℚ) (2608998519335,2614320780774), powerIntervalFromScaled (591452725173007459/1000000000000000000:ℚ) (4611320076326,4616737149970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (165615156353062769/500000000000000000:ℚ) (1962020630672,1966873079549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (207263606487687231/500000000000000000:ℚ) (2730854528983,2736235921887), powerIntervalFromScaled (591452725173007459/1000000000000000000:ℚ) (4611320076326,4616737149970)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (120138137/321218400:ℚ) (1243101568237,1255387527539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (337649635377,343089543325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (200590861997037463/1000000000000000000:ℚ) (936813022962,940183506154), powerIntervalFromScaled (722919609335442591/1000000000000000000:ℚ) (6198805606827,6203303454082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1243101568237,1255387527539), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (262510613110837463/1000000000000000000:ℚ) (1392711048643,1396881414451), powerIntervalFromScaled (743958240243142591/1000000000000000000:ℚ) (6466527041574,6470804157684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (337649635377,343089543325), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (365014572624237463/1000000000000000000:ℚ) (2263988834718,2269095382542), powerIntervalFromScaled (834503433529142591/1000000000000000000:ℚ) (7659321048787,7662419485114)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651)⟩,⟨powerIntervalFromScaled (502178554056490937/1000000000000000000:ℚ) (3623137189832,3628720525312), powerIntervalFromScaled (621413089462429217/1000000000000000000:ℚ) (4959711496205,4964989336971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (713423611/1284873600:ℚ) (2872847637977,2889799575821)⟩,⟨powerIntervalFromScaled (577484019539490937/1000000000000000000:ℚ) (4451698454656,4457166162171), powerIntervalFromScaled (683253147522829217/1000000000000000000:ℚ) (5704063012385,5708922050523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984)⟩,⟨powerIntervalFromScaled (676569385823190937/1000000000000000000:ℚ) (5622010490674,5626923289314), powerIntervalFromScaled (785453355221829217/1000000000000000000:ℚ) (7005101418188,7008884276387)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797)⟩,⟨powerIntervalFromScaled (13471885387220781/25000000000000000:ℚ) (4020052033184,4025612257532), powerIntervalFromScaled (299049762265297671/500000000000000000:ℚ) (4687905916857,4693295704229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2872847637977,2889799575821), powerIntervalFromScaled (2455702391/4282912000:ℚ) (3075286301391,3092439328958)⟩,⟨powerIntervalFromScaled (15534028281818281/25000000000000000:ℚ) (4959100273671,4964378391988), powerIntervalFromScaled (336680464027397671/500000000000000000:ℚ) (5582758214282,5587696090613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293)⟩,⟨powerIntervalFromScaled (17944071995980781/25000000000000000:ℚ) (6133742521933,6138291393886), powerIntervalFromScaled (386120172550447671/500000000000000000:ℚ) (6832106285061,6836054985480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591)⟩,⟨powerIntervalFromScaled (538909801420927301/1000000000000000000:ℚ) (4020430134862,4025990307879), powerIntervalFromScaled (298361692881260959/500000000000000000:ℚ) (4672016474907,4677412080418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (3075286301391,3092439328958), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223)⟩,⟨powerIntervalFromScaled (628902604157727301/1000000000000000000:ℚ) (5048069035224,5053305559127), powerIntervalFromScaled (339594172769660959/500000000000000000:ℚ) (5654116326491,5659008304224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293), powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374)⟩,⟨powerIntervalFromScaled (721963555542627301/1000000000000000000:ℚ) (6186726297033,6191233695859), powerIntervalFromScaled (387714897853210959/500000000000000000:ℚ) (6873737632887,6877647023499)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622)⟩,⟨powerIntervalFromScaled (107110799368832283/200000000000000000:ℚ) (3983584248107,3989149169145), powerIntervalFromScaled (11839252554951429/20000000000000000:ℚ) (4617180905599,4622595958867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3502078317287,3519453733502)⟩,⟨powerIntervalFromScaled (126676418891232283/200000000000000000:ℚ) (5101155025009,5106365595239), powerIntervalFromScaled (13639236742007429/20000000000000000:ℚ) (5688180593175,5693050177851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176)⟩,⟨powerIntervalFromScaled (144487946977752283/200000000000000000:ℚ) (6192741661978,6197244308690), powerIntervalFromScaled (15498104756693429/20000000000000000:ℚ) (6866885083457,6870800970822)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4632600894238,4649445746477)⟩,⟨powerIntervalFromScaled (27213042168292179/50000000000000000:ℚ) (4079408349805,4084959858842), powerIntervalFromScaled (35837483323168937/62500000000000000:ℚ) (4405369712498,4410850504642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3502078317287,3519453733502), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3613361588264,3630753351850)⟩,⟨powerIntervalFromScaled (32306504141427179/50000000000000000:ℚ) (5253203304721,5258334933664), powerIntervalFromScaled (41954087412562687/62500000000000000:ℚ) (5557169289050,5562123288699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338)⟩,⟨powerIntervalFromScaled (36646801688987179/50000000000000000:ℚ) (6325812944491,6330208216016), powerIntervalFromScaled (47515300878050187/62500000000000000:ℚ) (6676261025271,6680353448194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4632600894238,4649445746477), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587)⟩,⟨powerIntervalFromScaled (539902309627276161/1000000000000000000:ℚ) (4031348507437,4036907174925), powerIntervalFromScaled (35540661554733089/62500000000000000:ℚ) (4351695697396,4357190724425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3613361588264,3630753351850), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657)⟩,⟨powerIntervalFromScaled (645895237420276161/1000000000000000000:ℚ) (5250389286892,5255522438029), powerIntervalFromScaled (41910907217070589/62500000000000000:ℚ) (5548741067696,5553700338821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063)⟩,⟨powerIntervalFromScaled (730281992679676161/1000000000000000000:ℚ) (6292079336646,6296502232784), powerIntervalFromScaled (47332529080026839/62500000000000000:ℚ) (6638443715683,6642570187901)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4944367696969,4960821883820)⟩,⟨powerIntervalFromScaled (534707923633623191/1000000000000000000:ℚ) (3974311809631,3979877844320), powerIntervalFromScaled (563065236990284173/1000000000000000000:ℚ) (4288842491472,4294352910836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3841453399435,3858828662482)⟩,⟨powerIntervalFromScaled (644907245767423191/1000000000000000000:ℚ) (5238556061410,5243695588489), powerIntervalFromScaled (669131030299884173/1000000000000000000:ℚ) (5531144984652,5536115198759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3023726116647,3040834069810)⟩,⟨powerIntervalFromScaled (726706705034623191/1000000000000000000:ℚ) (6246728223216,6251187825405), powerIntervalFromScaled (753474968622184173/1000000000000000000:ℚ) (6588819505819,6592990162272)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4944367696969,4960821883820), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723)⟩,⟨powerIntervalFromScaled (264340147090558627/500000000000000000:ℚ) (3908454221934,3914027217795), powerIntervalFromScaled (556646681882889277/1000000000000000000:ℚ) (4216977149075,4222503455007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3841453399435,3858828662482), powerIntervalFromScaled (331943657/513949440:ℚ) (3958268328573,3975610158599)⟩,⟨powerIntervalFromScaled (321584436896758627/500000000000000000:ℚ) (5217756347667,5222906983721), powerIntervalFromScaled (666938111636289277/1000000000000000000:ℚ) (5504447722245,5509434377226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3023726116647,3040834069810), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548)⟩,⟨powerIntervalFromScaled (361106178349308627/500000000000000000:ℚ) (6189869058486,6194373975648), powerIntervalFromScaled (748710839915089277/1000000000000000000:ℚ) (6527507110919,6531731575844)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5266880621584,5282833240264)⟩,⟨powerIntervalFromScaled (521822175205758883/1000000000000000000:ℚ) (3833954486529,3839533326730), powerIntervalFromScaled (68674760538783421/125000000000000000:ℚ) (4136289277173,4141831205160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3958268328573,3975610158599), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4076933466148,4094224689989)⟩,⟨powerIntervalFromScaled (640683030233258883/1000000000000000000:ℚ) (5188059367272,5193225646301), powerIntervalFromScaled (82999887225233421/125000000000000000:ℚ) (5468732473392,5473740815675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3315731694603,3333042095134)⟩,⟨powerIntervalFromScaled (716801289718758883/1000000000000000000:ℚ) (6121634462454,6126192714857), powerIntervalFromScaled (92878847500195921/125000000000000000:ℚ) (6454648382171,6458935653355)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5266880621584,5282833240264), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500)⟩,⟨powerIntervalFromScaled (64267059977838013/125000000000000000:ℚ) (3751014653992,3756597415847), powerIntervalFromScaled (21652911960425879/40000000000000000:ℚ) (4046991564952,4052547997306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4076933466148,4094224689989), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (79681597592838013/125000000000000000:ℚ) (5149550914565,5154737094098), powerIntervalFromScaled (26412700582169879/40000000000000000:ℚ) (5424099049163,5429133996829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3315731694603,3333042095134), powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242)⟩,⟨powerIntervalFromScaled (88809501981063013/125000000000000000:ℚ) (6042180533042,6046799436744), powerIntervalFromScaled (29457507668349879/40000000000000000:ℚ) (6370408636939,6374766970652)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5770882957449,5785867475239)⟩,⟨powerIntervalFromScaled (19543640956496441/40000000000000000:ℚ) (3479575644314,3485151453448), powerIntervalFromScaled (269753292354460369/500000000000000000:ℚ) (4026994080143,4032553353443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084)⟩,⟨powerIntervalFromScaled (24842733093116441/40000000000000000:ℚ) (4955656257661,4960935937743), powerIntervalFromScaled (331489644586410369/500000000000000000:ℚ) (5456357118175,5461372892759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242), powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432)⟩,⟨powerIntervalFromScaled (27495598231724441/40000000000000000:ℚ) (5755039275001,5759864011045), powerIntervalFromScaled (368008446643260369/500000000000000000:ℚ) (6365044195537,6369406997619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5770882957449,5785867475239), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6120427532282,6134617745208)⟩,⟨powerIntervalFromScaled (4685740882991507/10000000000000000:ℚ) (3271515726877,3277064576110), powerIntervalFromScaled (259085647621134951/500000000000000000:ℚ) (3794483461805,3800064511339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469)⟩,⟨powerIntervalFromScaled (6105468530730507/10000000000000000:ℚ) (4832412726895,4837745886745), powerIntervalFromScaled (325426750238834951/500000000000000000:ℚ) (5309904112724,5315004585121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482)⟩,⟨powerIntervalFromScaled (6694813201717507/10000000000000000:ℚ) (5535413366391,5540380933781), powerIntervalFromScaled (358605192161734951/500000000000000000:ℚ) (6126784720935,6131338987722)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6120427532282,6134617745208), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516)⟩,⟨powerIntervalFromScaled (204135513225265363/500000000000000000:ℚ) (2670324204153,2675677279215), powerIntervalFromScaled (50191824513393667/100000000000000000:ℚ) (3620369354486,3625952627550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469), powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067)⟩,⟨powerIntervalFromScaled (285121321297715363/500000000000000000:ℚ) (4369665266461,4375155638951), powerIntervalFromScaled (64414906277763667/100000000000000000:ℚ) (5229481089733,5234625479112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554)⟩,⟨powerIntervalFromScaled (306165093473365363/500000000000000000:ℚ) (4853231539446,4858555996480), powerIntervalFromScaled (70313396792683667/100000000000000000:ℚ) (5950374192804,5955061203739)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (221235893535362769/500000000000000000:ℚ) (3006483655163,3011968896049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (302411099210912769/500000000000000000:ℚ) (4765777384305,4771137482438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (323485914248062769/500000000000000000:ℚ) (5263293442344,5268419594425)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488)⟩,⟨powerIntervalFromScaled (277902753689/1250000000000:ℚ) (1090174527001,1093845220519), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632)⟩,⟨powerIntervalFromScaled (64831688273/625000000000:ℚ) (354415474494,356215366735), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969), powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9719505043013879/40000000000000000:ℚ) (1242773018903,1246709775365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886)⟩,⟨powerIntervalFromScaled (5216518113694121/40000000000000000:ℚ) (496639722749,498906526481), powerIntervalFromScaled (73022240910647717/200000000000000000:ℚ) (2264872300846,2269979498125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12519089858094,12532427093013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49241517161387717/200000000000000000:ℚ) (1267122769244,1271099250236)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425)⟩,⟨powerIntervalFromScaled (2579224153955781/25000000000000000:ℚ) (351590226060,353380060001), powerIntervalFromScaled (137575738660460959/500000000000000000:ℚ) (1492677856208,1496990166318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780)⟩,⟨powerIntervalFromScaled (65505915321789041/500000000000000000:ℚ) (500004906879,502281925636), powerIntervalFromScaled (6702372118121719/25000000000000000:ℚ) (1436597886819,1440831865830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12519089858094,12532427093013), powerIntervalFromScaled (14941994551/12848736000:ℚ) (13750124615454,13770893379962)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54213156837310959/500000000000000000:ℚ) (378314124831,380197754675)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (151739398487790937/1000000000000000000:ℚ) (620859476833,623482113284), powerIntervalFromScaled (338704431929329217/1000000000000000000:ℚ) (2027622832070,2032536135009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (101663584943870783/1000000000000000000:ℚ) (344054865988,345817703178), powerIntervalFromScaled (251956685128809063/1000000000000000000:ℚ) (1310973999084,1315020235757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/12848736000:ℚ) (13750124615454,13770893379962), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183964493630529217/1000000000000000000:ℚ) (824644402145,827771422314)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327)⟩,⟨powerIntervalFromScaled (58329262230162599/250000000000000000:ℚ) (1170563669445,1174378304122), powerIntervalFromScaled (335491614299542591/1000000000000000000:ℚ) (1999338145319,2004225612108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353)⟩,⟨powerIntervalFromScaled (122521534997857409/1000000000000000000:ℚ) (452986874550,455117937236), powerIntervalFromScaled (51056566034862401/250000000000000000:ℚ) (961945046587,965367187166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (31832944913/25697472000:ℚ) (15710909905051,15744584435730)⟩,⟨powerIntervalFromScaled (19910181425012599/250000000000000000:ℚ) (240074596795,241436407347), powerIntervalFromScaled (187346840639842591/1000000000000000000:ℚ) (847088947441,850266445273)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522)⟩,⟨powerIntervalFromScaled (255574406971811731/1000000000000000000:ℚ) (1338812944835,1342902304704), powerIntervalFromScaled (36181189718933941/100000000000000000:ℚ) (2234770892204,2239855665214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353), powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785)⟩,⟨powerIntervalFromScaled (11420929598436059/100000000000000000:ℚ) (408427020339,410412905162), powerIntervalFromScaled (199424975901188269/1000000000000000000:ℚ) (928798518999,932152314652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/25697472000:ℚ) (15710909905051,15744584435730), powerIntervalFromScaled (649651937/513949440:ℚ) (16395109380893,16433570105280)⟩,⟨powerIntervalFromScaled (108475454730811731/1000000000000000000:ℚ) (378566872361,380451375255), powerIntervalFromScaled (22066601026513941/100000000000000000:ℚ) (1078225469511,1081874014176)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408)⟩,⟨powerIntervalFromScaled (276545433243149227/1000000000000000000:ℚ) (1503837281149,1508164792812), powerIntervalFromScaled (386864144875931363/1000000000000000000:ℚ) (2466542290449,2471784440072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080)⟩,⟨powerIntervalFromScaled (107528782656868637/1000000000000000000:ℚ) (373707410433,375575082395), powerIntervalFromScaled (196265942421850773/1000000000000000000:ℚ) (907194414636,910502700783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16395109380893,16433570105280), powerIntervalFromScaled (649651937/503872000:ℚ) (17094668400880,17138163667429)⟩,⟨powerIntervalFromScaled (136421711947749227/1000000000000000000:ℚ) (530732487795,533101214749), powerIntervalFromScaled (253122339278031363/1000000000000000000:ℚ) (1319923345376,1323983541836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178)⟩,⟨powerIntervalFromScaled (296217760274892207/1000000000000000000:ℚ) (1664139815092,1668672250514), powerIntervalFromScaled (410633942199556387/1000000000000000000:ℚ) (2693134778208,2698498766673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820)⟩,⟨powerIntervalFromScaled (102495177236243613/1000000000000000000:ℚ) (348211008901,349988766923), powerIntervalFromScaled (194762231681507793/1000000000000000000:ℚ) (896968376755,900254849986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17094668400880,17138163667429), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692)⟩,⟨powerIntervalFromScaled (163468459181092207/1000000000000000000:ℚ) (692873353596,695684386404), powerIntervalFromScaled (284702852350956387/1000000000000000000:ℚ) (1569675000673,1574089668126)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859)⟩,⟨powerIntervalFromScaled (168782924315533291/500000000000000000:ℚ) (2017584472635,2022488675215), powerIntervalFromScaled (100068965048422319/250000000000000000:ℚ) (2593606814575,2598921000907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14193211839664,14216786660913)⟩,⟨powerIntervalFromScaled (30589565825227681/250000000000000000:ℚ) (452097417803,454225650136), powerIntervalFromScaled (85970036374216709/500000000000000000:ℚ) (746442893575,749386611614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692), powerIntervalFromScaled (4547563559/3426329600:ℚ) (18172879189449,18224399868839)⟩,⟨powerIntervalFromScaled (106295728237533291/500000000000000000:ℚ) (1020580198471,1024119023425), powerIntervalFromScaled (69600764372922319/250000000000000000:ℚ) (1518750112120,1523097742114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222)⟩,⟨powerIntervalFromScaled (173433744630299629/500000000000000000:ℚ) (2100059754051,2105036511397), powerIntervalFromScaled (82146403080898439/200000000000000000:ℚ) (2694082882523,2699447318231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14193211839664,14216786660913), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644)⟩,⟨powerIntervalFromScaled (24299701790661561/200000000000000000:ℚ) (447423011974,449536325926), powerIntervalFromScaled (86017800937400371/500000000000000000:ℚ) (747054244242,749999441960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3426329600:ℚ) (18172879189449,18224399868839), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18539998477475,18594322376178)⟩,⟨powerIntervalFromScaled (112965566551849629/500000000000000000:ℚ) (1116358302666,1120076837746), powerIntervalFromScaled (58603936860018439/200000000000000000:ℚ) (1637726020521,1642226366849)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207)⟩,⟨powerIntervalFromScaled (88959742972682483/250000000000000000:ℚ) (2180607239259,2185650106990), powerIntervalFromScaled (84171812395541449/200000000000000000:ℚ) (2792559333683,2797967498519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14656903145406,14683485136115)⟩,⟨powerIntervalFromScaled (24211870546298551/200000000000000000:ℚ) (445041394727,447147079215), powerIntervalFromScaled (43137717784967517/250000000000000000:ℚ) (750354548247,753307720713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18539998477475,18594322376178), powerIntervalFromScaled (69512757259/51394944000:ℚ) (18910982352446,18968174246677)⟩,⟨powerIntervalFromScaled (59760312090882483/250000000000000000:ℚ) (1213138028881,1217025459080), powerIntervalFromScaled (61481911664941449/200000000000000000:ℚ) (1757637820994,1762278794979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763)⟩,⟨powerIntervalFromScaled (9111973725524451/25000000000000000:ℚ) (2259093857924,2264196797855), powerIntervalFromScaled (53831934825363271/125000000000000000:ℚ) (2888895690756,2894341533346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14656903145406,14683485136115), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224)⟩,⟨powerIntervalFromScaled (15130300993874229/125000000000000000:ℚ) (444949582286,447054972266), powerIntervalFromScaled (4337182783488049/25000000000000000:ℚ) (756364416784,759332054684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (18910982352446,18968174246677), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373)⟩,⟨powerIntervalFromScaled (6298015234111951/25000000000000000:ℚ) (1310697338728,1314743142372), powerIntervalFromScaled (40196415982988271/125000000000000000:ℚ) (1878276222322,1883046133079)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120)⟩,⟨powerIntervalFromScaled (372786104116019647/1000000000000000000:ℚ) (2335393431306,2340550799974), powerIntervalFromScaled (440119779321567147/1000000000000000000:ℚ) (2982957982992,2988435908790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15128442669780,15158154493844)⟩,⟨powerIntervalFromScaled (121449251906032853/1000000000000000000:ℚ) (447155679357,449268137877), powerIntervalFromScaled (174846321687180353/1000000000000000000:ℚ) (765113617728,768102184862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19664559805080,19727683761017)⟩,⟨powerIntervalFromScaled (264568052545019647/1000000000000000000:ℚ) (1408829521238,1413023491115), powerIntervalFromScaled (335503674811267147/1000000000000000000:ℚ) (1999444083364,2004331648048)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120), powerIntervalFromScaled (291352211413/205579776000:ℚ) (20870556668809,20943459063932)⟩,⟨powerIntervalFromScaled (393565838170674163/1000000000000000000:ℚ) (2529778574420,2535057785275), powerIntervalFromScaled (432216203829341951/1000000000000000000:ℚ) (2904340368000,2909791793424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15128442669780,15158154493844), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15247555358383,15278068971558)⟩,⟨powerIntervalFromScaled (134322805408058049/1000000000000000000:ℚ) (518741011880,521074280516), powerIntervalFromScaled (163822583257925837/1000000000000000000:ℚ) (695086836034,697903472875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19664559805080,19727683761017), powerIntervalFromScaled (47424591401/34263296000:ℚ) (19855375735372,19920023869724)⟩,⟨powerIntervalFromScaled (289789130272074163/1000000000000000000:ℚ) (1611182343895,1615649791587), powerIntervalFromScaled (329872684408541951/1000000000000000000:ℚ) (1950179041607,1955020154355)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (20870556668809,20943459063932), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062)⟩,⟨powerIntervalFromScaled (15903285148545741/40000000000000000:ℚ) (2567921610182,2573222011950), powerIntervalFromScaled (87316624280536289/200000000000000000:ℚ) (2947695060657,2953161493876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15247555358383,15278068971558), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987)⟩,⟨powerIntervalFromScaled (26989763600963711/200000000000000000:ℚ) (522308321544,524652182201), powerIntervalFromScaled (6588720093158259/40000000000000000:ℚ) (700693843942,703524628564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47424591401/34263296000:ℚ) (19855375735372,19920023869724), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701)⟩,⟨powerIntervalFromScaled (11842561414797741/40000000000000000:ℚ) (1662867052307,1667397956179), powerIntervalFromScaled (67307584513316289/200000000000000000:ℚ) (2008535497966,2013431432150)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21209165758563,21284874383771)⟩,⟨powerIntervalFromScaled (50189325894641109/125000000000000000:ℚ) (2605446045074,2610766455004), powerIntervalFromScaled (440866083619087633/1000000000000000000:ℚ) (2990416363694,2995896638976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15487255513404,15519396054056)⟩,⟨powerIntervalFromScaled (135681749352412367/1000000000000000000:ℚ) (526494879832,528851123922), powerIntervalFromScaled (20714965193833891/125000000000000000:ℚ) (706983630680,709830204728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701), powerIntervalFromScaled (8445475181/6046464000:ℚ) (20239916899626,20307663161239)⟩,⟨powerIntervalFromScaled (37785056039991109/125000000000000000:ℚ) (1714584526866,1719176484994), powerIntervalFromScaled (343144961365887633/1000000000000000000:ℚ) (2066925591356,2071873802051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21209165758563,21284874383771), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197)⟩,⟨powerIntervalFromScaled (40536311864110751/100000000000000000:ℚ) (2642338292399,2647677573804), powerIntervalFromScaled (27816557369945719/62500000000000000:ℚ) (3032489904485,3037982906837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15487255513404,15519396054056), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15607843379684,15640809101972)⟩,⟨powerIntervalFromScaled (8532611450210531/62500000000000000:ℚ) (531306412521,533676826138), powerIntervalFromScaled (16682790587479249/100000000000000000:ℚ) (713962931916,716826926742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6046464000:ℚ) (20239916899626,20307663161239), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20433643103689,20502963420474)⟩,⟨powerIntervalFromScaled (30843823274740751/100000000000000000:ℚ) (1766313669003,1770964325239), powerIntervalFromScaled (21855853040426969/62500000000000000:ℚ) (2125328235510,2130326228802)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21550642878103,21629207665369)⟩,⟨powerIntervalFromScaled (409127509965810677/1000000000000000000:ℚ) (2678585118815,2683942180216), powerIntervalFromScaled (89835890718526961/200000000000000000:ℚ) (3073901656658,3079406320963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15607843379684,15640809101972), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15728923370629,15762722115222)⟩,⟨powerIntervalFromScaled (27493820284413039/200000000000000000:ℚ) (536749302907,539135665473), powerIntervalFromScaled (168042718556889323/1000000000000000000:ℚ) (721639056528,724522091694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20433643103689,20502963420474), powerIntervalFromScaled (144872381951/102789888000:ℚ) (20628340365856,20699251469412)⟩,⟨powerIntervalFromScaled (314537253843610677/1000000000000000000:ℚ) (1818033960778,1822741005012), powerIntervalFromScaled (71236766799386961/200000000000000000:ℚ) (2183722877740,2188768210851)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21550642878103,21629207665369), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211)⟩,⟨powerIntervalFromScaled (412807629556337463/1000000000000000000:ℚ) (2714173637186,2719547431441), powerIntervalFromScaled (226604760869518523/500000000000000000:ℚ) (3114637933277,3120153243421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15728923370629,15762722115222), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585)⟩,⟨powerIntervalFromScaled (69261942011781477/500000000000000000:ℚ) (542830585050,545234667934), powerIntervalFromScaled (169364321191062537/1000000000000000000:ℚ) (730019879700,732923561460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (20628340365856,20699251469412), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937)⟩,⟨powerIntervalFromScaled (320577378331637463/1000000000000000000:ℚ) (1869725436601,1874486604947), powerIntervalFromScaled (181307684355818523/500000000000000000:ℚ) (2242089474733,2247179756085)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21894990416580,21976461560549)⟩,⟨powerIntervalFromScaled (26025207964384353/62500000000000000:ℚ) (2749091299863,2754480823285), powerIntervalFromScaled (457154955230543423/1000000000000000000:ℚ) (3154685380425,3160210368405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585), powerIntervalFromScaled (64166217079/51394944000:ℚ) (15972560519066,16008048916135)⟩,⟨powerIntervalFromScaled (139686309210856577/1000000000000000000:ℚ) (549557935810,551981500914), powerIntervalFromScaled (10674554609009397/62500000000000000:ℚ) (739113835220,742039754975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21020649983368,21094793065839)⟩,⟨powerIntervalFromScaled (20409904652146853/62500000000000000:ℚ) (1921368657141,1926181732068), powerIntervalFromScaled (368988105759543423/1000000000000000000:ℚ) (2300408470145,2305541359381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21894990416580,21976461560549), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123)⟩,⟨powerIntervalFromScaled (20995722758173327/50000000000000000:ℚ) (2783325892319,2788730183785), powerIntervalFromScaled (46101558867588551/100000000000000000:ℚ) (3194030971122,3199564716154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (15972560519066,16008048916135), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16095118071232,16131463141243)⟩,⟨powerIntervalFromScaled (14095655341211449/100000000000000000:ℚ) (556939665755,559384464061), powerIntervalFromScaled (8616426729396673/50000000000000000:ℚ) (748929907027,751879639748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21020649983368,21094793065839), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21218263293380,21294047672824)⟩,⟨powerIntervalFromScaled (16624020592113327/50000000000000000:ℚ) (1972944685221,1977807495626), powerIntervalFromScaled (37530189974598551/100000000000000000:ℚ) (2358660773780,2363833981734)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22242210747163,22326638703592)⟩,⟨powerIntervalFromScaled (105835216465212837/250000000000000000:ℚ) (2816865527173,2822283667222), powerIntervalFromScaled (232395629192536743/500000000000000000:ℚ) (3232661999589,3238203627198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16095118071232,16131463141243), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16218168537417,16255378206584)⟩,⟨powerIntervalFromScaled (71167395657863257/500000000000000000:ℚ) (564984709009,567452479091), powerIntervalFromScaled (43492865132812163/250000000000000000:ℚ) (759477620081,762452722713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21218263293380,21294047672824), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21416849570862,21494292188535)⟩,⟨powerIntervalFromScaled (84585765420887837/250000000000000000:ℚ) (2024435063505,2029345484739), powerIntervalFromScaled (190778303439686743/500000000000000000:ℚ) (2416827742232,2422039030872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22242210747163,22326638703592), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539)⟩,⟨powerIntervalFromScaled (426682414124174169/1000000000000000000:ℚ) (2849698638534,2855129748449), powerIntervalFromScaled (234240901167299719/500000000000000000:ℚ) (3270566075805,3276114756909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16218168537417,16255378206584), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142)⟩,⟨powerIntervalFromScaled (71910597952550281/500000000000000000:ℚ) (573702612149,576195078646), powerIntervalFromScaled (175721806850425831/1000000000000000000:ℚ) (770767030606,773769040438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21416849570862,21494292188535), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568)⟩,⟨powerIntervalFromScaled (344146296494074169/1000000000000000000:ℚ) (2075821793806,2080777747650), powerIntervalFromScaled (193876042468749719/500000000000000000:ℚ) (2474891160861,2480138343180)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22592306227262,22679741711485)⟩,⟨powerIntervalFromScaled (429938956022877127/1000000000000000000:ℚ) (2881813976670,2887257217560), powerIntervalFromScaled (59010882516918121/125000000000000000:ℚ) (3307731120386,3313286070367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16465748994219,16504711725213)⟩,⟨powerIntervalFromScaled (18176992311481879/125000000000000000:ℚ) (583103522229,585622394277), powerIntervalFromScaled (177579727319322873/1000000000000000000:ℚ) (782808715783,785839148787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568), powerIntervalFromScaled (148770293573/102789888000:ℚ) (21816942916947,21897753042489)⟩,⟨powerIntervalFromScaled (349889990188877127/1000000000000000000:ℚ) (2127087317863,2132086772468), powerIntervalFromScaled (49236024154468121/125000000000000000:ℚ) (2532833226980,2538114166867)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22592306227262,22679741711485), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889)⟩,⟨powerIntervalFromScaled (433110349065403357/1000000000000000000:ℚ) (2913200602976,2918655174842), powerIntervalFromScaled (475606872999427107/1000000000000000000:ℚ) (3344145359718,3349705837490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16465748994219,16504711725213), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16590279374460,16630130610413)⟩,⟨powerIntervalFromScaled (147119188748172893/1000000000000000000:ℚ) (593198174023,595745143648), powerIntervalFromScaled (179545374238896643/1000000000000000000:ℚ) (795613762936,798674112089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (21816942916947,21897753042489), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22018450925296,22100970423853)⟩,⟨powerIntervalFromScaled (355574018033903357/1000000000000000000:ℚ) (2178214499461,2183255469248), powerIntervalFromScaled (399964792595827107/1000000000000000000:ℚ) (2590636534153,2595949146227)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889), powerIntervalFromScaled (304736940169/205579776000:ℚ) (22945279198754,23035773184161)⟩,⟨powerIntervalFromScaled (109049113042854381/250000000000000000:ℚ) (2943847885234,2949313026030), powerIntervalFromScaled (479041083709697457/1000000000000000000:ℚ) (3379797321375,3385362628438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16590279374460,16630130610413), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16715303447979,16756051199677)⟩,⟨powerIntervalFromScaled (148931114738702543/1000000000000000000:ℚ) (603997876601,606574617072), powerIntervalFromScaled (45404724616095619/250000000000000000:ℚ) (809193758297,812285491865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22018450925296,22100970423853), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22220933780639,22305179800215)⟩,⟨powerIntervalFromScaled (90299564154804381/250000000000000000:ℚ) (2229186607769,2234267153295), powerIntervalFromScaled (405981745315097457/1000000000000000000:ℚ) (2648284057506,2653626306920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (22945279198754,23035773184161), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668)⟩,⟨powerIntervalFromScaled (87839425128797607/200000000000000000:ℚ) (2973745493131,2979220477814), powerIntervalFromScaled (120597384147332679/250000000000000000:ℚ) (3414675829776,3420245309266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16715303447979,16756051199677), powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270)⟩,⟨powerIntervalFromScaled (37712970737617321/250000000000000000:ℚ) (615514499312,618122663451), powerIntervalFromScaled (36760089886702393/200000000000000000:ℚ) (823560775393,826685335193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22220933780639,22305179800215), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153)⟩,⟨powerIntervalFromScaled (73352516766497607/200000000000000000:ℚ) (2279987301798,2285105529590), powerIntervalFromScaled (102984728784457679/250000000000000000:ℚ) (2705759139981,2711129042209)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23301131988194,23394735704738)⟩,⟨powerIntervalFromScaled (110528057786021581/250000000000000000:ℚ) (3002883394046,3008367533620), powerIntervalFromScaled (485652077471664279/1000000000000000000:ℚ) (3448770002076,3454343037803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270), powerIntervalFromScaled (66029185583/51394944000:ℚ) (16966833447312,17009398346787)⟩,⟨powerIntervalFromScaled (152881658323435721/1000000000000000000:ℚ) (627760457283,630401675736), powerIntervalFromScaled (46522543798228419/250000000000000000:ℚ) (838727363132,841886162763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22628825891848,22716576602279)⟩,⟨powerIntervalFromScaled (93066719708396581/250000000000000000:ℚ) (2330600615872,2335754678236), powerIntervalFromScaled (417836167225764279/1000000000000000000:ℚ) (2763045479432,2768441100025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23301131988194,23394735704738), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23480139037556,23575316910670)⟩,⟨powerIntervalFromScaled (55617703958059171/125000000000000000:ℚ) (3031251849070,3036744489623), powerIntervalFromScaled (244414276836164687/500000000000000000:ℚ) (3482069244296,3487645259779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (16966833447312,17009398346787), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17093339757839,17136825331159)⟩,⟨powerIntervalFromScaled (77510302139385313/500000000000000000:ℚ) (640748696513,643424575982), powerIntervalFromScaled (23561027802965829/125000000000000000:ℚ) (854706533632,857900956684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22628825891848,22716576602279), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258)⟩,⟨powerIntervalFromScaled (47213877753734171/125000000000000000:ℚ) (2381010946048,2386199040847), powerIntervalFromScaled (211836684065564687/500000000000000000:ℚ) (2820127116534,2825546570856)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23480139037556,23575316910670), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215)⟩,⟨powerIntervalFromScaled (432369989300005501/1000000000000000000:ℚ) (2905863636004,2911315605286), powerIntervalFromScaled (510123711008594967/1000000000000000000:ℚ) (3707943417426,3713527122394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17093339757839,17136825331159), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893)⟩,⟨powerIntervalFromScaled (144425651723605033/1000000000000000000:ℚ) (577260059013,579762545121), powerIntervalFromScaled (206309938671694499/1000000000000000000:ℚ) (976445893077,979897383572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779)⟩,⟨powerIntervalFromScaled (367779692846905501/1000000000000000000:ℚ) (2289312928128,2294437885576), powerIntervalFromScaled (450368091864994967/1000000000000000000:ℚ) (3085898579131,3091406463260)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24203378297561,24304982143372)⟩,⟨powerIntervalFromScaled (437282452182754443/1000000000000000000:ℚ) (2954657171948,2960125924664), powerIntervalFromScaled (103238377879074139/200000000000000000:ℚ) (3773138345460,3778720330736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17604311532602,17651560952802)⟩,⟨powerIntervalFromScaled (29830045932325861/200000000000000000:ℚ) (605308117669,607888449915), powerIntervalFromScaled (211965540351545557/1000000000000000000:ℚ) (1016154394837,1019684594827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656)⟩,⟨powerIntervalFromScaled (378049562519354443/1000000000000000000:ℚ) (2384157118339,2389347283082), powerIntervalFromScaled (92388023844754139/200000000000000000:ℚ) (3203476558603,3209012296127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24203378297561,24304982143372), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179)⟩,⟨powerIntervalFromScaled (220924659400289277/500000000000000000:ℚ) (3000251710665,3005735041070), powerIntervalFromScaled (521913550658976379/1000000000000000000:ℚ) (3834944064274,3840522841140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17604311532602,17651560952802), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863)⟩,⟨powerIntervalFromScaled (154313960872623621/1000000000000000000:ℚ) (636448316822,639112764839), powerIntervalFromScaled (109028678847660723/500000000000000000:ℚ) (1059490738681,1063104150590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656), powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639)⟩,⟨powerIntervalFromScaled (194038161930889277/500000000000000000:ℚ) (2477942082700,2483191093443), powerIntervalFromScaled (473270062704976379/1000000000000000000:ℚ) (3319955573108,3325512446274)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179), powerIntervalFromScaled (158503137431/102789888000:ℚ) (24938168916185,25046407198859)⟩,⟨powerIntervalFromScaled (3568556467113759/8000000000000000:ℚ) (3042584682082,3048080605859), powerIntervalFromScaled (52728753385448253/100000000000000000:ℚ) (3893287389051,3898861750657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18123206856895,18174350956836)⟩,⟨powerIntervalFromScaled (15991809034781747/100000000000000000:ℚ) (670807449698,673562023087), powerIntervalFromScaled (1796691979381441/8000000000000000:ℚ) (1106579255843,1110280033548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764)⟩,⟨powerIntervalFromScaled (3182872654579359/8000000000000000:ℚ) (2570558614007,2575860448878), powerIntervalFromScaled (48435691064498253/100000000000000000:ℚ) (3435222227668,3440793911775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (24938168916185,25046407198859), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027)⟩,⟨powerIntervalFromScaled (22497107929320769/50000000000000000:ℚ) (3081597908482,3087104646516), powerIntervalFromScaled (532312698891930403/1000000000000000000:ℚ) (3948099341729,3953668346903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18123206856895,18174350956836), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398)⟩,⟨powerIntervalFromScaled (165963841670969597/1000000000000000000:ℚ) (708519195690,711369611559), powerIntervalFromScaled (11577702367129231/50000000000000000:ℚ) (1157549998250,1161341915979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819)⟩,⟨powerIntervalFromScaled (20369847924305769/50000000000000000:ℚ) (2661902148589,2667251119630), powerIntervalFromScaled (495199670871130403/1000000000000000000:ℚ) (3549167398313,3554747955455)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25684528918292,25799612096895)⟩,⟨powerIntervalFromScaled (113366531199396963/250000000000000000:ℚ) (3117237533492,3122753495454), powerIntervalFromScaled (134246981452434343/250000000000000000:ℚ) (3999315078326,4004878035212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18650037739767,18705208661270)⟩,⟨powerIntervalFromScaled (43113104438190657/250000000000000000:ℚ) (749723592023,752675241576), powerIntervalFromScaled (59740269248653037/250000000000000000:ℚ) (1212538375782,1216424796619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795)⟩,⟨powerIntervalFromScaled (104172273115671963/250000000000000000:ℚ) (2751872502315,2757263249520), powerIntervalFromScaled (126449342499934343/250000000000000000:ℚ) (3661686010679,3667269883166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25684528918292,25799612096895), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480)⟩,⟨powerIntervalFromScaled (456640479594716383/1000000000000000000:ℚ) (3149453961341,3154977729105), powerIntervalFromScaled (135328028521657749/250000000000000000:ℚ) (4046873825144,4052430274665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18650037739767,18705208661270), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345)⟩,⟨powerIntervalFromScaled (44846250381717251/250000000000000000:ℚ) (794566527026,797624441378), powerIntervalFromScaled (246808638257783617/1000000000000000000:ℚ) (1271684804401,1275668648481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329)⟩,⟨powerIntervalFromScaled (425734638308616383/1000000000000000000:ℚ) (2840373635107,2845801120071), powerIntervalFromScaled (129037263192882749/250000000000000000:ℚ) (3772676840704,3778258844193)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26825800394097,26951549837045)⟩,⟨powerIntervalFromScaled (211947109082870211/500000000000000000:ℚ) (2822294154711,2827714479085), powerIntervalFromScaled (583977504611164861/1000000000000000000:ℚ) (4525675153408,4531120455108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277)⟩,⟨powerIntervalFromScaled (159512389265635139/1000000000000000000:ℚ) (668300629975,671048720084), powerIntervalFromScaled (145333904953579789/500000000000000000:ℚ) (1618388154894,1622864598792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424)⟩,⟨powerIntervalFromScaled (199481360999270211/500000000000000000:ℚ) (2581075542342,2586383051936), powerIntervalFromScaled (571185073749064861/1000000000000000000:ℚ) (4380313707917,4385801269308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26825800394097,26951549837045), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (213600019704737231/500000000000000000:ℚ) (2854795612457,2860228684163), powerIntervalFromScaled (591452725173007459/1000000000000000000:ℚ) (4611320076326,4616737149970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (154930542519612769/500000000000000000:ℚ) (1778336631192,1783000598163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (207263606487687231/500000000000000000:ℚ) (2730854528983,2736235921887), powerIntervalFromScaled (591452725173007459/1000000000000000000:ℚ) (4611320076326,4616737149970)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T13Pack4Fast.wy smallRowParametersB1T13Pack4Fast.wz smallRowParametersB1T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7868252273129/8000000000000:ℚ),(4598732273129/8000000000000:ℚ),(-7303/50000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (31885837/160609200:ℚ) (324634067974,329925451648)⟩,⟨powerIntervalFromScaled (16231703398587231/500000000000000000:ℚ) (63957821776,64449788531), powerIntervalFromScaled (707413888178343423/1000000000000000000:ℚ) (6003836182411,6008483791125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (85987307/3212184000:ℚ) (4640704744,4811800346)⟩,⟨powerIntervalFromScaled (232035237087231/500000000000000000:ℚ) (122114123,124227537), powerIntervalFromScaled (559486661446843423/1000000000000000000:ℚ) (4248726806562,4254246321047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (3978399/2141456000:ℚ) (16228494,17281774)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (559486661446843423/1000000000000000000:ℚ) (4248726806562,4254246321047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (324634067974,329925451648), powerIntervalFromScaled (12240313/200761500:ℚ) (26572819285,27326657473)⟩,⟨powerIntervalFromScaled (510390675998737463/1000000000000000000:ℚ) (3710803928827,3716387594587), powerIntervalFromScaled (901260942231642591/1000000000000000000:ℚ) (8579316845545,8581310973432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/3212184000:ℚ) (4640704744,4811800346), powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437)⟩,⟨powerIntervalFromScaled (487695764702337463/1000000000000000000:ℚ) (3470182329957,3475757337427), powerIntervalFromScaled (868749577101442591/1000000000000000000:ℚ) (8127083164375,8129639865295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (16228494,17281774), powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112)⟩,⟨powerIntervalFromScaled (466984997634837463/1000000000000000000:ℚ) (3255175879651,3260721777620), powerIntervalFromScaled (868266774217442591/1000000000000000000:ℚ) (8120426898142,8122991599765)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (26572819285,27326657473), powerIntervalFromScaled (306312941/1606092000:ℚ) (298151668207,303133053599)⟩,⟨powerIntervalFromScaled (836150671761690937/1000000000000000000:ℚ) (7681615640216,7684689218093), powerIntervalFromScaled (492029846874960959/500000000000000000:ℚ) (9765940438761,9766291259150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437), powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586)⟩,⟨powerIntervalFromScaled (800042487562990937/1000000000000000000:ℚ) (7197721962217,7201312553884), powerIntervalFromScaled (480864036589110959/500000000000000000:ℚ) (9441047985881,9441871644901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444)⟩,⟨powerIntervalFromScaled (758526319077190937/1000000000000000000:ℚ) (6654029295438,6658141774422), powerIntervalFromScaled (470623195210960959/500000000000000000:ℚ) (9146194737705,9147432872906)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (298151668207,303133053599), powerIntervalFromScaled (1433642201/6424368000:ℚ) (415962305402,422248264161)⟩,⟨powerIntervalFromScaled (188620528278052283/200000000000000000:ℚ) (9172793081015,9173994410809), powerIntervalFromScaled (19612974927597429/20000000000000000:ℚ) (9716087760240,9716512211726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586), powerIntervalFromScaled (310303069/1027898880:ℚ) (789317328847,798828003043)⟩,⟨powerIntervalFromScaled (181088933500412283/200000000000000000:ℚ) (8638082060693,8640000392714), powerIntervalFromScaled (18897811977821429/20000000000000000:ℚ) (9198436312810,9199602048226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482)⟩,⟨powerIntervalFromScaled (171528202491632283/200000000000000000:ℚ) (7974377527403,7977115685194), powerIntervalFromScaled (18073181766357429/20000000000000000:ℚ) (8612985778417,8614936554159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (415962305402,422248264161), powerIntervalFromScaled (821016319/3212184000:ℚ) (554637098081,562255097063)⟩,⟨powerIntervalFromScaled (47648995415362179/50000000000000000:ℚ) (9314741933481,9315744874789), powerIntervalFromScaled (61894652734958089/62500000000000000:ℚ) (9857569539358,9857784022202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (789317328847,798828003043), powerIntervalFromScaled (1401204777/4282912000:ℚ) (936044317649,946561391916)⟩,⟨powerIntervalFromScaled (45727463941097179/50000000000000000:ℚ) (8766411573460,8768162285461), powerIntervalFromScaled (59561183838426839/62500000000000000:ℚ) (9314728003739,9315730964677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486)⟩,⟨powerIntervalFromScaled (43000904613247179/50000000000000000:ℚ) (8006976052853,8009675843558), powerIntervalFromScaled (56591479272020589/62500000000000000:ℚ) (8638349243519,8640267229539)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (554637098081,562255097063), powerIntervalFromScaled (3492455713/12848736000:ℚ) (631907432785,640192760575)⟩,⟨powerIntervalFromScaled (966770835958123191/1000000000000000000:ℚ) (9514103529130,9514822320648), powerIntervalFromScaled (986315874897584173/1000000000000000000:ℚ) (9798960686000,9799262524047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (936044317649,946561391916), powerIntervalFromScaled (17464109261/51394944000:ℚ) (1014376572274,1025384976131)⟩,⟨powerIntervalFromScaled (928251614402523191/1000000000000000000:ℚ) (8960689045918,8962180597265), powerIntervalFromScaled (948175152940784173/1000000000000000000:ℚ) (9245603958427,9246703939732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1592133083892,1605992878636)⟩,⟨powerIntervalFromScaled (870190824152023191/1000000000000000000:ℚ) (8146963655645,8149496411459), powerIntervalFromScaled (893931410183684173/1000000000000000000:ℚ) (8476676670227,8478801719239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (3492455713/12848736000:ℚ) (631907432785,640192760575), powerIntervalFromScaled (74016923/256974720:ℚ) (714519565806,723468654622)⟩,⟨powerIntervalFromScaled (484191512095608627/500000000000000000:ℚ) (9537497801793,9538182832119), powerIntervalFromScaled (987892708301289277/1000000000000000000:ℚ) (9822059633337,9822327106122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17464109261/51394944000:ℚ) (1014376572274,1025384976131), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1096041681748,1107531757257)⟩,⟨powerIntervalFromScaled (464988356963858627/500000000000000000:ℚ) (8985245120105,8986703457270), powerIntervalFromScaled (949645794352389277/1000000000000000000:ℚ) (9266748145323,9267818532130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1592133083892,1605992878636), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075)⟩,⟨powerIntervalFromScaled (434137668072958627/500000000000000000:ℚ) (8120544923744,8123109483574), powerIntervalFromScaled (891870143190589277/1000000000000000000:ℚ) (8447883058762,8450044497864)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (714519565806,723468654622), powerIntervalFromScaled (3909236587/12848736000:ℚ) (802510796037,812116937298)⟩,⟨powerIntervalFromScaled (968893805502358883/1000000000000000000:ℚ) (9544913541705,9545587851935), powerIntervalFromScaled (123546746759820921/125000000000000000:ℚ) (9829113152151,9829370114718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1096041681748,1107531757257), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1181054288529,1193015116238)⟩,⟨powerIntervalFromScaled (930803987608358883/1000000000000000000:ℚ) (8997028680188,8998471042975), powerIntervalFromScaled (118777720310545921/125000000000000000:ℚ) (9275033374117,9276092144552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1832819996962,1847547719886)⟩,⟨powerIntervalFromScaled (865350727243558883/1000000000000000000:ℚ) (8080261492703,8082874296703), powerIntervalFromScaled (111100243760570921/125000000000000000:ℚ) (8405082199040,8407297456057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (802510796037,812116937298), powerIntervalFromScaled (257351689/803046000:ℚ) (895916616090,906170094171)⟩,⟨powerIntervalFromScaled (121037909769450513/125000000000000000:ℚ) (9536340182266,9537026885243), powerIntervalFromScaled (39510391262613879/40000000000000000:ℚ) (9820111721876,9820382095828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1181054288529,1193015116238), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345)⟩,⟨powerIntervalFromScaled (116341935779775513/125000000000000000:ℚ) (8996052768571,8997496455240), powerIntervalFromScaled (37996217292645879/40000000000000000:ℚ) (9270482709900,9271547862019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1832819996962,1847547719886), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785)⟩,⟨powerIntervalFromScaled (107677342874275513/125000000000000000:ℚ) (8026204147672,8028881213396), powerIntervalFromScaled (35389154458913879/40000000000000000:ℚ) (8348371303722,8350657360345)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (15/64:ℚ) (461542740407,468287765460)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (895916616090,906170094171), powerIntervalFromScaled (4326017461/12848736000:ℚ) (994770889549,1005659103243)⟩,⟨powerIntervalFromScaled (38664474444480441/40000000000000000:ℚ) (9511797664778,9512519779266), powerIntervalFromScaled (986050625098043017/1000000000000000000:ℚ) (9795076774625,9795384382834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1361178316874,1374043015315)⟩,⟨powerIntervalFromScaled (37190938796192441/40000000000000000:ℚ) (8982350903183,8983813160313), powerIntervalFromScaled (948699428723143017/1000000000000000000:ℚ) (9253139966263,9254229408172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2091470558574,2106964273897)⟩,⟨powerIntervalFromScaled (34259253761864441/40000000000000000:ℚ) (7958489726017,7961246509958), powerIntervalFromScaled (879653164428543017/1000000000000000000:ℚ) (8277873794205,8280247047985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (461542740407,468287765460), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (994770889549,1005659103243), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1099106002879,1110613576247)⟩,⟨powerIntervalFromScaled (48191014967607063/50000000000000000:ℚ) (9471336517534,9472116802436), powerIntervalFromScaled (491623695527010369/500000000000000000:ℚ) (9754060793176,9754429194542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1361178316874,1374043015315), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1456316861245,1469612319894)⟩,⟨powerIntervalFromScaled (46396021249372063/50000000000000000:ℚ) (8955977175338,8957475088245), powerIntervalFromScaled (473303324160760369/500000000000000000:ℚ) (9223069863171,9224201303739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2091470558574,2106964273897), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2227574618098,2243409339975)⟩,⟨powerIntervalFromScaled (42527036148967063/50000000000000000:ℚ) (7877261444978,7880112704447), powerIntervalFromScaled (436788712075760369/500000000000000000:ℚ) (8193739666017,8196215792787)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1099106002879,1110613576247), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1324341679719,1337031245691)⟩,⟨powerIntervalFromScaled (9483327382508507/10000000000000000:ℚ) (9247868902504,9248965717175), powerIntervalFromScaled (492674495349634951/500000000000000000:ℚ) (9784805503484,9785128360044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1456316861245,1469612319894), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599)⟩,⟨powerIntervalFromScaled (9149437713600507/10000000000000000:ℚ) (8771985687603,8773729054083), powerIntervalFromScaled (474813952431334951/500000000000000000:ℚ) (9266490845399,9267561592775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2227574618098,2243409339975), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969)⟩,⟨powerIntervalFromScaled (8290511884230507/10000000000000000:ℚ) (7585676302588,7588856152392), powerIntervalFromScaled (436251064588684951/500000000000000000:ℚ) (8178878270724,8181372433290)⟩⟩])

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1324341679719,1337031245691), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1571857778286,1585636929770)⟩,⟨powerIntervalFromScaled (468074225662565363/500000000000000000:ℚ) (9073273939734,9074612377047), powerIntervalFromScaled (973222093854559093/1000000000000000000:ℚ) (9607827799342,9608410811184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1871013644886,1885864798225)⟩,⟨powerIntervalFromScaled (453062832239815363/500000000000000000:ℚ) (8647659643459,8649565564733), powerIntervalFromScaled (939975065589359093/1000000000000000000:ℚ) (9127992175428,9129255430889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2817555603496,2834441098578)⟩,⟨powerIntervalFromScaled (405634017222165363/500000000000000000:ℚ) (7347072068548,7350508197628), powerIntervalFromScaled (854314140970959093/1000000000000000000:ℚ) (7928825727338,7931617159344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1571857778286,1585636929770), powerIntervalFromScaled (144618763/321218400:ℚ) (1841871649662,1856628962456)⟩,⟨powerIntervalFromScaled (91958053390310849/100000000000000000:ℚ) (8837587686014,8839244200499), powerIntervalFromScaled (95677522053353667/100000000000000000:ℚ) (9369471487253,9370397060355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1871013644886,1885864798225), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410)⟩,⟨powerIntervalFromScaled (89379039960770849/100000000000000000:ℚ) (8474705905383,8476833449826), powerIntervalFromScaled (92685963387353667/100000000000000000:ℚ) (8940890541105,8942408797410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2817555603496,2834441098578), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930)⟩,⟨powerIntervalFromScaled (78951339195570849/100000000000000000:ℚ) (7058537312420,7062267628012), powerIntervalFromScaled (83220543801253667/100000000000000000:ℚ) (7628253597099,7631386509584)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1841871649662,1856628962456), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (471751417517012769/500000000000000000:ℚ) (9178530735876,9179724110872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (458894169442962769/500000000000000000:ℚ) (8812212660933,8813902857775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (406840176119912769/500000000000000000:ℚ) (7379295229270,7382697425610)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (674132563/803046000:ℚ) (6900655562831,6912741261501)⟩,⟨powerIntervalFromScaled (4364158738499/10000000000000:ℚ) (2946030828579,2951496703650), powerIntervalFromScaled (34924948019339559/40000000000000000:ℚ) (8187467801512,8189951544804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553)⟩,⟨powerIntervalFromScaled (5321391343447/10000000000000:ℚ) (3946202082651,3951771292607), powerIntervalFromScaled (34924948019339559/40000000000000000:ℚ) (8187467801512,8189951544804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592)⟩,⟨powerIntervalFromScaled (348366930301/1250000000000:ℚ) (1521086386949,1525437148517), powerIntervalFromScaled (29062007141855559/40000000000000000:ℚ) (6244745157750,6249206353623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6900655562831,6912741261501), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (698850466595309063/1000000000000000000:ℚ) (5897021669574,5901747276280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (8794888437166121/40000000000000000:ℚ) (1072513416787,1076151302604), powerIntervalFromScaled (794826183210809063/1000000000000000000:ℚ) (7128658144179,7132318581956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (540577989147209063/1000000000000000000:ℚ) (4038786959959,4044344576072)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527434020030442591/1000000000000000000:ℚ) (3894881696674,3900455918925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (774911230477362537/1000000000000000000:ℚ) (6866963355793,6870879169008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (613975732201842591/1000000000000000000:ℚ) (4872467303955,4877783599572)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23138079218890,23230254798588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (582534279034443423/1000000000000000000:ℚ) (4509199414991,4514649866575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219)⟩,⟨powerIntervalFromScaled (30866245802456577/1000000000000000000:ℚ) (59374417271,59837876591), powerIntervalFromScaled (271721733095610723/500000000000000000:ℚ) (4070381506474,4075934425845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801)⟩,⟨powerIntervalFromScaled (8030857672739277/500000000000000000:ℚ) (22670251814,22880597487), powerIntervalFromScaled (630155560755743423/1000000000000000000:ℚ) (5062899705073,5068129063091)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23138079218890,23230254798588), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25317888655070,25429596209074)⟩,⟨powerIntervalFromScaled (201995509654516383/1000000000000000000:ℚ) (946498171496,949888681811), powerIntervalFromScaled (56560643487598253/100000000000000000:ℚ) (4317402718115,4322906315187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454)⟩,⟨powerIntervalFromScaled (12229698858601747/100000000000000000:ℚ) (451763756063,453890925960), powerIntervalFromScaled (406506649792783617/1000000000000000000:ℚ) (2653332405452,2658677158999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088)⟩,⟨powerIntervalFromScaled (249201830051316383/1000000000000000000:ℚ) (1289901501532,1293914500239), powerIntervalFromScaled (59051286147738253/100000000000000000:ℚ) (4600523540623,4605944306528)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25317888655070,25429596209074), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (138204432753387231/500000000000000000:ℚ) (1502742796761,1507068823077), powerIntervalFromScaled (662251553534164861/1000000000000000000:ℚ) (5447531575872,5452552624852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (202861425207712769/500000000000000000:ℚ) (2645795235443,2651136244954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (150544173719687231/500000000000000000:ℚ) (1704627413421,1709207803207), powerIntervalFromScaled (662251553534164861/1000000000000000000:ℚ) (5447531575872,5452552624852)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (322836769/535364000:ℚ) (3422218348048,3439571780108)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171978589005512769/500000000000000000:ℚ) (2074140659877,2079095154924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (120138137/321218400:ℚ) (1243101568237,1255387527539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3422218348048,3439571780108), powerIntervalFromScaled (120138137/160609200:ℚ) (5403687247460,5419398669897)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (526046562262042591/1000000000000000000:ℚ) (3879789484320,3885364986039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1243101568237,1255387527539), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (262510613110837463/1000000000000000000:ℚ) (1392711048643,1396881414451), powerIntervalFromScaled (743958240243142591/1000000000000000000:ℚ) (6466527041574,6470804157684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (200590861997037463/1000000000000000000:ℚ) (936813022962,940183506154), powerIntervalFromScaled (722919609335442591/1000000000000000000:ℚ) (6198805606827,6203303454082)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5403687247460,5419398669897), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5973918624548,5988453520099)⟩,⟨powerIntervalFromScaled (267618625111690937/1000000000000000000:ℚ) (1432837907404,1437066517046), powerIntervalFromScaled (391858882509929217/1000000000000000000:ℚ) (2513623150122,2518893123242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (713423611/1284873600:ℚ) (2872847637977,2889799575821)⟩,⟨powerIntervalFromScaled (577484019539490937/1000000000000000000:ℚ) (4451698454656,4457166162171), powerIntervalFromScaled (683253147522829217/1000000000000000000:ℚ) (5704063012385,5708922050523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651)⟩,⟨powerIntervalFromScaled (502178554056490937/1000000000000000000:ℚ) (3623137189832,3628720525312), powerIntervalFromScaled (621413089462429217/1000000000000000000:ℚ) (4959711496205,4964989336971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5973918624548,5988453520099), powerIntervalFromScaled (878544601/1070728000:ℚ) (6574450612168,6587469549761)⟩,⟨powerIntervalFromScaled (6796452729810781/25000000000000000:ℚ) (1466418970187,1470695008423), powerIntervalFromScaled (194662556611810959/500000000000000000:ℚ) (2489703833665,2494959839959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2872847637977,2889799575821), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223)⟩,⟨powerIntervalFromScaled (15009337166155781/25000000000000000:ℚ) (4714199963372,4719579943582), powerIntervalFromScaled (349716105940360959/500000000000000000:ℚ) (5904258442035,5908978856324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591)⟩,⟨powerIntervalFromScaled (12759517097735781/25000000000000000:ℚ) (3710696851504,3716280518793), powerIntervalFromScaled (312085404178260959/500000000000000000:ℚ) (4992187311483,4997450241365)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6574450612168,6587469549761), powerIntervalFromScaled (431016251/513949440:ℚ) (6886131081796,6898259902275)⟩,⟨powerIntervalFromScaled (59100295515772283/200000000000000000:ℚ) (1658212035060,1662737324820), powerIntervalFromScaled (7060377039675429/20000000000000000:ℚ) (2155182768318,2160205264443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3502078317287,3519453733502)⟩,⟨powerIntervalFromScaled (126676418891232283/200000000000000000:ℚ) (5101155025009,5106365595239), powerIntervalFromScaled (13639236742007429/20000000000000000:ℚ) (5688180593175,5693050177851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622)⟩,⟨powerIntervalFromScaled (107110799368832283/200000000000000000:ℚ) (3983584248107,3989149169145), powerIntervalFromScaled (11839252554951429/20000000000000000:ℚ) (4617180905599,4622595958867)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6886131081796,6898259902275), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7044833747948,7056483646660)⟩,⟨powerIntervalFromScaled (15177852667377179/50000000000000000:ℚ) (1725268121886,1729872394761), powerIntervalFromScaled (20803757634381437/62500000000000000:ℚ) (1976266662511,1981132605599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3502078317287,3519453733502), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3613361588264,3630753351850)⟩,⟨powerIntervalFromScaled (32306504141427179/50000000000000000:ℚ) (5253203304721,5258334933664), powerIntervalFromScaled (41954087412562687/62500000000000000:ℚ) (5557169289050,5562123288699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4632600894238,4649445746477)⟩,⟨powerIntervalFromScaled (27213042168292179/50000000000000000:ℚ) (4079408349805,4084959858842), powerIntervalFromScaled (35837483323168937/62500000000000000:ℚ) (4405369712498,4410850504642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7044833747948,7056483646660), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7205447994659,7216596085818)⟩,⟨powerIntervalFromScaled (298623364304176161/1000000000000000000:ℚ) (1684097702707,1688653961376), powerIntervalFromScaled (20464206219045589/62500000000000000:ℚ) (1928908002082,1933728477146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3613361588264,3630753351850), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657)⟩,⟨powerIntervalFromScaled (645895237420276161/1000000000000000000:ℚ) (5250389286892,5255522438029), powerIntervalFromScaled (41910907217070589/62500000000000000:ℚ) (5548741067696,5553700338821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4632600894238,4649445746477), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587)⟩,⟨powerIntervalFromScaled (539902309627276161/1000000000000000000:ℚ) (4031348507437,4036907174925), powerIntervalFromScaled (35540661554733089/62500000000000000:ℚ) (4351695697396,4357190724425)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7205447994659,7216596085818), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7367976262726,7378599430242)⟩,⟨powerIntervalFromScaled (292930168991423191/1000000000000000000:ℚ) (1636988645777,1641488087064), powerIntervalFromScaled (321234785239784173/1000000000000000000:ℚ) (1875379596390,1880146552240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3841453399435,3858828662482)⟩,⟨powerIntervalFromScaled (644907245767423191/1000000000000000000:ℚ) (5238556061410,5243695588489), powerIntervalFromScaled (669131030299884173/1000000000000000000:ℚ) (5531144984652,5536115198759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4944367696969,4960821883820)⟩,⟨powerIntervalFromScaled (534707923633623191/1000000000000000000:ℚ) (3974311809631,3979877844320), powerIntervalFromScaled (563065236990284173/1000000000000000000:ℚ) (4288842491472,4294352910836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7367976262726,7378599430242), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7532420970329,7542495869710)⟩,⟨powerIntervalFromScaled (143240151341208627/500000000000000000:ℚ) (1584140541049,1588573789721), powerIntervalFromScaled (314285825307189277/1000000000000000000:ℚ) (1815892352102,1820597106231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3841453399435,3858828662482), powerIntervalFromScaled (331943657/513949440:ℚ) (3958268328573,3975610158599)⟩,⟨powerIntervalFromScaled (321584436896758627/500000000000000000:ℚ) (5217756347667,5222906983721), powerIntervalFromScaled (666938111636289277/1000000000000000000:ℚ) (5504447722245,5509434377226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4944367696969,4960821883820), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723)⟩,⟨powerIntervalFromScaled (264340147090558627/500000000000000000:ℚ) (3908454221934,3914027217795), powerIntervalFromScaled (556646681882889277/1000000000000000000:ℚ) (4216977149075,4222503455007)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7532420970329,7542495869710), powerIntervalFromScaled (267237269/302323200:ℚ) (7698784513477,7708287573698)⟩,⟨powerIntervalFromScaled (279276741862358883/1000000000000000000:ℚ) (1525780309012,1530137345909), powerIntervalFromScaled (38322979203283421/125000000000000000:ℚ) (1750683598528,1755316764662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3958268328573,3975610158599), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4076933466148,4094224689989)⟩,⟨powerIntervalFromScaled (640683030233258883/1000000000000000000:ℚ) (5188059367272,5193225646301), powerIntervalFromScaled (82999887225233421/125000000000000000:ℚ) (5468732473392,5473740815675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5266880621584,5282833240264)⟩,⟨powerIntervalFromScaled (521822175205758883/1000000000000000000:ℚ) (3833954486529,3839533326730), powerIntervalFromScaled (68674760538783421/125000000000000000:ℚ) (4136289277173,4141831205160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7698784513477,7708287573698), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7867069266436,7875976691771)⟩,⟨powerIntervalFromScaled (33915327299450513/125000000000000000:ℚ) (1462163545656,1466433638885), powerIntervalFromScaled (11925296392853879/40000000000000000:ℚ) (1680018330003,1684569748566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4076933466148,4094224689989), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (79681597592838013/125000000000000000:ℚ) (5149550914565,5154737094098), powerIntervalFromScaled (26412700582169879/40000000000000000:ℚ) (5424099049163,5429133996829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5266880621584,5282833240264), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500)⟩,⟨powerIntervalFromScaled (64267059977838013/125000000000000000:ℚ) (3751014653992,3756597415847), powerIntervalFromScaled (21652911960425879/40000000000000000:ℚ) (4046991564952,4052547997306)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (15/64:ℚ) (461542740407,468287765460)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7867069266436,7875976691771), powerIntervalFromScaled (7726969997/8565824000:ℚ) (8037277582151,8045565353972)⟩,⟨powerIntervalFromScaled (10504849441564441/40000000000000000:ℚ) (1393576177107,1397747816986), powerIntervalFromScaled (288935360063443017/1000000000000000000:ℚ) (1604190719823,1608649391936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4319826713940,4336964070766)⟩,⟨powerIntervalFromScaled (25339254574388441/40000000000000000:ℚ) (5102333483806,5107543468354), powerIntervalFromScaled (655897095870943017/1000000000000000000:ℚ) (5370664046734,5375730113654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5600178178084,5615514747173)⟩,⟨powerIntervalFromScaled (20225051868760441/40000000000000000:ℚ) (3659860729227,3665444590221), powerIntervalFromScaled (532424391407043017/1000000000000000000:ℚ) (3949320423763,3954889296408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (461542740407,468287765460), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (8037277582151,8045565353972), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8209411792644,8217055671189)⟩,⟨powerIntervalFromScaled (12658804492897063/50000000000000000:ℚ) (1320336489114,1324397327793), powerIntervalFromScaled (139498360896910369/500000000000000000:ℚ) (1523525960223,1527879986011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4319826713940,4336964070766), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084)⟩,⟨powerIntervalFromScaled (31438610643422063/50000000000000000:ℚ) (5046526457458,5051763722915), powerIntervalFromScaled (325370904307460369/500000000000000000:ℚ) (5308561084190,5313662305220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5600178178084,5615514747173), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5770882957449,5785867475239)⟩,⟨powerIntervalFromScaled (24814745472647063/50000000000000000:ℚ) (3560743445037,3566324590089), powerIntervalFromScaled (261353331100260369/500000000000000000:ℚ) (3843536751116,3849114961753)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8209411792644,8217055671189), powerIntervalFromScaled (397992053/428291200:ℚ) (8559467123808,8565749620633)⟩,⟨powerIntervalFromScaled (2254609007566507/10000000000000000:ℚ) (1112935328392,1116647662697), powerIntervalFromScaled (137159205861384951/500000000000000000:ℚ) (1486021454691,1490324637069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469)⟩,⟨powerIntervalFromScaled (6105468530730507/10000000000000000:ℚ) (4832412726895,4837745886745), powerIntervalFromScaled (325426750238834951/500000000000000000:ℚ) (5309904112724,5315004585121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5770882957449,5785867475239), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6120427532282,6134617745208)⟩,⟨powerIntervalFromScaled (4685740882991507/10000000000000000:ℚ) (3271515726877,3277064576110), powerIntervalFromScaled (259085647621134951/500000000000000000:ℚ) (3794483461805,3800064511339)⟩⟩])

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8559467123808,8565749620633), powerIntervalFromScaled (12172632653/12848736000:ℚ) (8917253512397,8922075057681)⟩,⟨powerIntervalFromScaled (101252319267015363/500000000000000000:ℚ) (950016553017,953414301325), powerIntervalFromScaled (249709549445659093/1000000000000000000:ℚ) (1293776901725,1297796052152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4959650741953,4976083347827)⟩,⟨powerIntervalFromScaled (298551904759715363/500000000000000000:ℚ) (4676407262904,4681801268847), powerIntervalFromScaled (635844326241959093/1000000000000000000:ℚ) (5130410639212,5135606547899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6120427532282,6134617745208), powerIntervalFromScaled (492774913/604646400:ℚ) (6480848826609,6494121653702)⟩,⟨powerIntervalFromScaled (222649989465965363/500000000000000000:ℚ) (3034850865866,3040344556041), powerIntervalFromScaled (493613508598259093/1000000000000000000:ℚ) (3532424072217,3538003677650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (12172632653/12848736000:ℚ) (8917253512397,8922075057681), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9282788900213,9286048215607)⟩,⟨powerIntervalFromScaled (17663860858800849/100000000000000000:ℚ) (776701569007,779717622180), powerIntervalFromScaled (22223564712243667/100000000000000000:ℚ) (1089548998108,1093218537097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4959650741953,4976083347827), powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067)⟩,⟨powerIntervalFromScaled (58077392844200849/100000000000000000:ℚ) (4489129580484,4494586182022), powerIntervalFromScaled (61799592416683667/100000000000000000:ℚ) (4919564496153,4924860324100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (492774913/604646400:ℚ) (6480848826609,6494121653702), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516)⟩,⟨powerIntervalFromScaled (41880231229710849/100000000000000000:ℚ) (2772467413950,2777867090875), powerIntervalFromScaled (46587611570123667/100000000000000000:ℚ) (3243789380255,3249333148096)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9282788900213,9286048215607), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (7848905442579207/250000000000000000:ℚ) (60881419541,61354309602), powerIntervalFromScaled (99705554989462769/500000000000000000:ℚ) (928703335535,932056932371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (302411099210912769/500000000000000000:ℚ) (4765777384305,4771137482438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (221235893535362769/500000000000000000:ℚ) (3006483655163,3011968896049)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3002886340417/10000000000000:ℚ) (1697958205357,1702530797388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488)⟩,⟨powerIntervalFromScaled (277902753689/1250000000000:ℚ) (1090174527001,1093845220519), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15193175385057,15223322394777)⟩,⟨powerIntervalFromScaled (200991084204623191/1000000000000000000:ℚ) (939569320555,942945518692), powerIntervalFromScaled (13398524025869879/40000000000000000:ℚ) (1994697519754,1999580689863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9793907223112,9794869319064)⟩,⟨powerIntervalFromScaled (8315288276982121/40000000000000000:ℚ) (987433804623,990907316585), powerIntervalFromScaled (319648560343976809/1000000000000000000:ℚ) (1861746314948,1866499271811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13197275103198,13214638448118)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5363788239233879/40000000000000000:ℚ) (517443151094,519772556890)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15193175385057,15223322394777), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16161992620614,16198807021717)⟩,⟨powerIntervalFromScaled (49853001262412283/200000000000000000:ℚ) (1290383519536,1294397284350), powerIntervalFromScaled (24775711029451839/62500000000000000:ℚ) (2556783935465,2562078238986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9793907223112,9794869319064), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886)⟩,⟨powerIntervalFromScaled (10407071231991911/62500000000000000:ℚ) (711978306001,714837357675), powerIntervalFromScaled (58132361976487717/200000000000000000:ℚ) (1618338915284,1622815297874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13197275103198,13214638448118), powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063)⟩,⟨powerIntervalFromScaled (9934995625232283/200000000000000000:ℚ) (119727374565,120533645116), powerIntervalFromScaled (12930464950364339/62500000000000000:ℚ) (980477203064,983936794638)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16161992620614,16198807021717), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16658227409526,16698565327748)⟩,⟨powerIntervalFromScaled (319953443741427301/1000000000000000000:ℚ) (1864364242304,1869119899044), powerIntervalFromScaled (200596754226610959/500000000000000000:ℚ) (2602375504082,2607694307759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886), powerIntervalFromScaled (13421754811/12848736000:ℚ) (10964331770813,10969116710790)⟩,⟨powerIntervalFromScaled (85875676621289041/500000000000000000:ℚ) (745235632459,748176426275), powerIntervalFromScaled (239565767213372699/1000000000000000000:ℚ) (1217063593007,1220957619770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14837366421648,14865137809065)⟩,⟨powerIntervalFromScaled (131698083669727301/1000000000000000000:ℚ) (503870037722,506158746593), powerIntervalFromScaled (108925378292460959/500000000000000000:ℚ) (1058011495858,1061622112453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16658227409526,16698565327748), powerIntervalFromScaled (331943657/256974720:ℚ) (17162362961967,17206352751582)⟩,⟨powerIntervalFromScaled (8526195128028281/25000000000000000:ℚ) (2048333602836,2053265443316), powerIntervalFromScaled (212950483505347671/500000000000000000:ℚ) (2842009403532,2847437527732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13421754811/12848736000:ℚ) (10964331770813,10969116710790), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780)⟩,⟨powerIntervalFromScaled (78541557234752329/500000000000000000:ℚ) (653353505160,656062639483), powerIntervalFromScaled (5708543968754219/25000000000000000:ℚ) (1133958999586,1137709167862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14837366421648,14865137809065), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425)⟩,⟨powerIntervalFromScaled (3974042658333281/25000000000000000:ℚ) (664902802275,667642081890), powerIntervalFromScaled (124540096747497671/500000000000000000:ℚ) (1288973610171,1292985133343)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17162362961967,17206352751582), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17674411568111,17722182919455)⟩,⟨powerIntervalFromScaled (90144319135682683/250000000000000000:ℚ) (2223540107416,2228616356769), powerIntervalFromScaled (449065899201429217/1000000000000000000:ℚ) (3072756339057,3078260692264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11782599972674,11791763739195)⟩,⟨powerIntervalFromScaled (143976018824570783/1000000000000000000:ℚ) (574613128751,577108162920), powerIntervalFromScaled (54674920476092317/250000000000000000:ℚ) (1064093956551,1067716047065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425), powerIntervalFromScaled (12838749773/10278988800:ℚ) (15987024517166,16022613784161)⟩,⟨powerIntervalFromScaled (46249100428057683/250000000000000000:ℚ) (831471371824,834613842937), powerIntervalFromScaled (279108985672029217/1000000000000000000:ℚ) (1524429630794,1528784864212)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17674411568111,17722182919455), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17933407065182,17983118244760)⟩,⟨powerIntervalFromScaled (790902661063571/2000000000000000:ℚ) (2547662389510,2552951643852), powerIntervalFromScaled (444373566274612659/1000000000000000000:ℚ) (3025549368675,3031040332873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11782599972674,11791763739195), powerIntervalFromScaled (9335954979/8565824000:ℚ) (11992012155926,12002340853271)⟩,⟨powerIntervalFromScaled (153704172874287341/1000000000000000000:ℚ) (632744857460,635399425380), powerIntervalFromScaled (387459658023829/2000000000000000:ℚ) (889969101650,893240542865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (15987024517166,16022613784161), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16281497428834,16319153809636)⟩,⟨powerIntervalFromScaled (453425250874571/2000000000000000:ℚ) (1122054510103,1125783328633), powerIntervalFromScaled (277977122762212659/1000000000000000000:ℚ) (1515326569107,1519669600277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17933407065182,17983118244760), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (404424683639790937/1000000000000000000:ℚ) (2633326982909,2638661727328), powerIntervalFromScaled (454381618952073133/1000000000000000000:ℚ) (3126517922976,3132036185075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9335954979/8565824000:ℚ) (11992012155926,12002340853271), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (148736502285326867/1000000000000000000:ℚ) (602834918679,605408467503), powerIntervalFromScaled (189714807285809063/1000000000000000000:ℚ) (862917169082,866129719488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16281497428834,16319153809636), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (239233720004990937/1000000000000000000:ℚ) (1214578036855,1218467889098), powerIntervalFromScaled (291631514587873133/1000000000000000000:ℚ) (1626303111364,1630789380669)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18457347963374,18511037713261)⟩,⟨powerIntervalFromScaled (412998843846769591/1000000000000000000:ℚ) (2716026895069,2721401541202), powerIntervalFromScaled (463992168392942591/1000000000000000000:ℚ) (3224473601483,3230013617042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (28473607063/25697472000:ℚ) (12416663206131,12429407371909)⟩,⟨powerIntervalFromScaled (144170865742257409/1000000000000000000:ℚ) (575759686881,578257951243), powerIntervalFromScaled (186103094981330409/1000000000000000000:ℚ) (838813192882,841972185087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (131733679919/102789888000:ℚ) (16878932224251,16920860055126)⟩,⟨powerIntervalFromScaled (251440218078769591/1000000000000000000:ℚ) (1307015070534,1311055102235), powerIntervalFromScaled (304974402579442591/1000000000000000000:ℚ) (1737154538130,1741772394186)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561), powerIntervalFromScaled (67/128:ℚ) (2535090373219,2551554198307)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18457347963374,18511037713261), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18589573838181,18644278956262)⟩,⟨powerIntervalFromScaled (430308580948517917/1000000000000000000:ℚ) (2885466447729,2890911033768), powerIntervalFromScaled (459828471173980727/1000000000000000000:ℚ) (3181915788901,3187446916255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28473607063/25697472000:ℚ) (12416663206131,12429407371909), powerIntervalFromScaled (57180085189/51394944000:ℚ) (12524041147686,12537407152964)⟩,⟨powerIntervalFromScaled (150858709155819273/1000000000000000000:ℚ) (615555552747,618163828311), powerIntervalFromScaled (173759894775782083/1000000000000000000:ℚ) (758116692295,761088534133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (16878932224251,16920860055126), powerIntervalFromScaled (264582753901/205579776000:ℚ) (17030061400176,17073085892387)⟩,⟨powerIntervalFromScaled (272467007036217917/1000000000000000000:ℚ) (1471262572725,1475545354857), powerIntervalFromScaled (302709164786480727/1000000000000000000:ℚ) (1718169970005,1722766072233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2535090373219,2551554198307), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18589573838181,18644278956262), powerIntervalFromScaled (1017399767/755808000:ℚ) (18722296343493,18778025160450)⟩,⟨powerIntervalFromScaled (108598630486787599/250000000000000000:ℚ) (2925940858283,2931399882831), powerIntervalFromScaled (464232909747466589/1000000000000000000:ℚ) (3226939812294,3232480316692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57180085189/51394944000:ℚ) (12524041147686,12537407152964), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353)⟩,⟨powerIntervalFromScaled (148979538362233411/1000000000000000000:ℚ) (604287356657,606864891054), powerIntervalFromScaled (43039686775587401/250000000000000000:ℚ) (747842565026,750789669628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264582753901/205579776000:ℚ) (17030061400176,17073085892387), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327)⟩,⟨powerIntervalFromScaled (69610819536662599/250000000000000000:ℚ) (1519073522729,1523421586552), powerIntervalFromScaled (309033610935166589/1000000000000000000:ℚ) (1771341365098,1775997602612)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (69/128:ℚ) (2698204962554,2714929431113)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18722296343493,18778025160450), powerIntervalFromScaled (23138685073/17131648000:ℚ) (18855515663540,18912276530175)⟩,⟨powerIntervalFromScaled (438379757332118103/1000000000000000000:ℚ) (2965591911825,2971064257335), powerIntervalFromScaled (46853665275463941/100000000000000000:ℚ) (3271130492878,3276679273958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353), powerIntervalFromScaled (11529165463/10278988800:ℚ) (12740256776821,12754888191945)⟩,⟨powerIntervalFromScaled (14720218106836059/100000000000000000:ℚ) (593691466360,596239802290), powerIntervalFromScaled (170659317144081897/1000000000000000000:ℚ) (738262100444,741185944654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17334446634203,17379699258732)⟩,⟨powerIntervalFromScaled (284340065728918103/1000000000000000000:ℚ) (1566727757754,1571138614661), powerIntervalFromScaled (31527892561033941/100000000000000000:ℚ) (1824356071260,1829069853643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2698204962554,2714929431113), powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (18855515663540,18912276530175), powerIntervalFromScaled (34824463141/25697472000:ℚ) (18989231981997,19047033269183)⟩,⟨powerIntervalFromScaled (88452812770528627/200000000000000000:ℚ) (3004403537421,3009888142802), powerIntervalFromScaled (236369725748023987/500000000000000000:ℚ) (3314470755728,3320026774468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11529165463/10278988800:ℚ) (12740256776821,12754888191945), powerIntervalFromScaled (28939349189/25697472000:ℚ) (12849094898729,12864369930750)⟩,⟨powerIntervalFromScaled (72763441173626013/500000000000000000:ℚ) (583759355343,586280060870), powerIntervalFromScaled (33852364963851373/200000000000000000:ℚ) (729368795892,732270878936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17334446634203,17379699258732), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17487703347275,17534087514045)⟩,⟨powerIntervalFromScaled (58031432183788627/200000000000000000:ℚ) (1614199204000,1618670424081), powerIntervalFromScaled (160722437991123987/500000000000000000:ℚ) (1877187681054,1881956482164)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585), powerIntervalFromScaled (71/128:ℚ) (2866702093783,2883646896752)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (18989231981997,19047033269183), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19123445481994,19182295580619)⟩,⟨powerIntervalFromScaled (27877951331242107/62500000000000000:ℚ) (3042360118437,3047855977778), powerIntervalFromScaled (14901283145993163/31250000000000000:ℚ) (3356943975945,3362506253393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28939349189/25697472000:ℚ) (12849094898729,12864369930750), powerIntervalFromScaled (19370523147/17131648000:ℚ) (12958420180447,12974346134926)⟩,⟨powerIntervalFromScaled (2249279435898731/15625000000000000:ℚ) (574482924372,576977591497), powerIntervalFromScaled (10497905439182893/62500000000000000:ℚ) (721156591088,724038433187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17487703347275,17534087514045), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17641669892338,17689197299377)⟩,⟨powerIntervalFromScaled (18493397364229607/62500000000000000:ℚ) (1661462573526,1665991785636), powerIntervalFromScaled (10235351017111913/31250000000000000:ℚ) (1929810530465,1934631888391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2866702093783,2883646896752), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19123445481994,19182295580619), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19258156346114,19318063667032)⟩,⟨powerIntervalFromScaled (449729012425111731/1000000000000000000:ℚ) (3079446484658,3084952645937), powerIntervalFromScaled (480841238289384873/1000000000000000000:ℚ) (3398533970944,3404101586938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19370523147/17131648000:ℚ) (12958420180447,12974346134926), powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785)⟩,⟨powerIntervalFromScaled (142483424135315127/1000000000000000000:ℚ) (565854521639,568324764897), powerIntervalFromScaled (166773517729588269/1000000000000000000:ℚ) (713619883361,716483024349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17641669892338,17689197299377), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522)⟩,⟨powerIntervalFromScaled (301551453459511731/1000000000000000000:ℚ) (1708493326642,1713078218370), powerIntervalFromScaled (333537769038384873/1000000000000000000:ℚ) (1982199665233,1987071182165)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (73/128:ℚ) (3040600256487,3057723414698)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19258156346114,19318063667032), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19393364756402,19454337730376)⟩,⟨powerIntervalFromScaled (226654611429660619/500000000000000000:ℚ) (3115647904857,3121163468630), powerIntervalFromScaled (484739745572731363/1000000000000000000:ℚ) (3439224993166,3444797085037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785), powerIntervalFromScaled (58577311567/51394944000:ℚ) (13178533083435,13195782891801)⟩,⟨powerIntervalFromScaled (141115738284768637/1000000000000000000:ℚ) (557866962615,560314417685), powerIntervalFromScaled (82841564016189381/500000000000000000:ℚ) (706753542379,709599540334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522), powerIntervalFromScaled (271275118279/205579776000:ℚ) (17951733775062,18001582897960)⟩,⟨powerIntervalFromScaled (153564123816310619/500000000000000000:ℚ) (1755267637367,1759905954931), powerIntervalFromScaled (339464262331131363/1000000000000000000:ℚ) (2034330809792,2039250151830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (3040600256487,3057723414698), powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19393364756402,19454337730376), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19529070894364,19591117972017)⟩,⟨powerIntervalFromScaled (456787641038360429/1000000000000000000:ℚ) (3150950079839,3156474197915), powerIntervalFromScaled (488536346877917497/1000000000000000000:ℚ) (3479001723248,3484577484505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58577311567/51394944000:ℚ) (13178533083435,13195782891801), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13289321132856,13307243918616)⟩,⟨powerIntervalFromScaled (139851058462182503/1000000000000000000:ℚ) (550513549496,552939871834), powerIntervalFromScaled (164695526258339571/1000000000000000000:ℚ) (700552924306,703383354193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (17951733775062,18001582897960), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18107831758058,18158859426872)⟩,⟨powerIntervalFromScaled (312624542904360429/1000000000000000000:ℚ) (1801762361679,1806451909733), powerIntervalFromScaled (345310492363417497/1000000000000000000:ℚ) (2086180338635,2091145235522)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859), powerIntervalFromScaled (75/128:ℚ) (3219917487349,3237175387812)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19529070894364,19591117972017), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19665274940974,19728404592735)⟩,⟨powerIntervalFromScaled (115041014532057143/250000000000000000:ℚ) (3185339135863,3190871009968), powerIntervalFromScaled (492230809609564343/1000000000000000000:ℚ) (3517849263557,3523427942562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13289321132856,13307243918616), powerIntervalFromScaled (59043053693/51394944000:ℚ) (13400597198398,13419200359044)⟩,⟨powerIntervalFromScaled (138689613759535657/1000000000000000000:ℚ) (543788090168,546194953664), powerIntervalFromScaled (40952729505642857/250000000000000000:ℚ) (695013885344,697830337661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18107831758058,18158859426872), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18264640863733,18316858917151)⟩,⟨powerIntervalFromScaled (79510036124407143/250000000000000000:ℚ) (1847955008222,1852693649607), powerIntervalFromScaled (351076242051164343/1000000000000000000:ℚ) (2137725249793,2142733494599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3219917487349,3237175387812), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19665274940974,19728404592735), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19801977076672,19866197792727)⟩,⟨powerIntervalFromScaled (463438267955849227/1000000000000000000:ℚ) (3218801618504,3224340498930), powerIntervalFromScaled (495822904141840619/1000000000000000000:ℚ) (3555753132129,3561334030750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59043053693/51394944000:ℚ) (13400597198398,13419200359044), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080)⟩,⟨powerIntervalFromScaled (137631630322859381/1000000000000000000:ℚ) (537684916578,540074012231), powerIntervalFromScaled (163029506301750773/1000000000000000000:ℚ) (690132794569,692936874005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18264640863733,18316858917151), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408)⟩,⟨powerIntervalFromScaled (323374860231749227/1000000000000000000:ℚ) (1893823711281,1898609366712), powerIntervalFromScaled (356761297209940619/1000000000000000000:ℚ) (2188943140279,2193992589025)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (77/128:ℚ) (3404671393221,3422018823671)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19801977076672,19866197792727), powerIntervalFromScaled (71279023723/51394944000:ℚ) (19939177481373,20004497771614)⟩,⟨powerIntervalFromScaled (466610066940645001/1000000000000000000:ℚ) (3251324486855,3256869671098), powerIntervalFromScaled (499312403743156387/1000000000000000000:ℚ) (3592699256957,3598281729219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080), powerIntervalFromScaled (19836265273/17131648000:ℚ) (13624614225871,13644600419904)⟩,⟨powerIntervalFromScaled (136677331427843613/1000000000000000000:ℚ) (532198902429,534571937042), powerIntervalFromScaled (162351491501154999/1000000000000000000:ℚ) (685906546017,688699870116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18580393720885,18635028198983)⟩,⟨powerIntervalFromScaled (328628500455245001/1000000000000000000:ℚ) (1939347205770,1944177853462), powerIntervalFromScaled (362365446480056387/1000000000000000000:ℚ) (2239812183299,2244900754536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3404671393221,3422018823671), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (19939177481373,20004497771614), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20076876334469,20143304728440)⟩,⟨powerIntervalFromScaled (469679254029918759/1000000000000000000:ℚ) (3282895108114,3288445939495), powerIntervalFromScaled (502699084501861051/1000000000000000000:ℚ) (3628673970612,3634257421327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19836265273/17131648000:ℚ) (13624614225871,13644600419904), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13737355609957,13758044507888)⟩,⟨powerIntervalFromScaled (135826937553338949/1000000000000000000:ℚ) (527325480095,529684174988), powerIntervalFromScaled (161777071520281241/1000000000000000000:ℚ) (682332569974,685116767806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18580393720885,18635028198983), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18739338108357,18795198695958)⟩,⟨powerIntervalFromScaled (333800877981118759/1000000000000000000:ℚ) (1984504804059,1989378479311), powerIntervalFromScaled (367888481253661051/1000000000000000000:ℚ) (2290311107071,2295436781415)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (79/128:ℚ) (3594879172431,3612269354263)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20076876334469,20143304728440), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20215073814829,20282618861677)⟩,⟨powerIntervalFromScaled (472645630636015753/1000000000000000000:ℚ) (3313501252494,3319057118772), powerIntervalFromScaled (505982725256375501/1000000000000000000:ℚ) (3663664005201,3669247888585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13737355609957,13758044507888), powerIntervalFromScaled (11994907589/10278988800:ℚ) (13850585854491,13871984944602)⟩,⟨powerIntervalFromScaled (135080666451124499/1000000000000000000:ℚ) (523060656655,525406746397), powerIntervalFromScaled (161306441815184247/1000000000000000000:ℚ) (679408843384,682185554221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18739338108357,18795198695958), powerIntervalFromScaled (277967482657/205579776000:ℚ) (18898994890518,18956093565160)⟩,⟨powerIntervalFromScaled (338891808024815753/1000000000000000000:ℚ) (2029276374472,2034191169197), powerIntervalFromScaled (373330195604675501/1000000000000000000:ℚ) (2340419175105,2345579994728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3594879172431,3612269354263), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20215073814829,20282618861677), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20353770100805,20422440369230)⟩,⟨powerIntervalFromScaled (475509000575992207/1000000000000000000:ℚ) (3343131088454,3348691420431), powerIntervalFromScaled (509163107527128561/1000000000000000000:ℚ) (3697656487617,3703240305905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11994907589/10278988800:ℚ) (13850585854491,13871984944602), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820)⟩,⟨powerIntervalFromScaled (134438733213871439/1000000000000000000:ℚ) (519401028966,521736260124), powerIntervalFromScaled (160939795457807793/1000000000000000000:ℚ) (677133899355,679904771350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (18898994890518,18956093565160), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178)⟩,⟨powerIntervalFromScaled (343901108144892207/1000000000000000000:ℚ) (2073642321304,2078596383523), powerIntervalFromScaled (378690386221928561/1000000000000000000:ℚ) (2390116167835,2395310235922)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (81/128:ℚ) (3790557634518,3807942254227)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20353770100805,20422440369230), powerIntervalFromScaled (962806773/685265920:ℚ) (20492965370234,20562769448441)⟩,⟨powerIntervalFromScaled (478269170013575437/1000000000000000000:ℚ) (3371773178253,3377337448358), powerIntervalFromScaled (128060003862972319/250000000000000000:ℚ) (3730638935106,3736222237141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820), powerIntervalFromScaled (60440280071/51394944000:ℚ) (14078513761175,14101355790524)⟩,⟨powerIntervalFromScaled (33475337584952681/250000000000000000:ℚ) (516343797669,518669927570), powerIntervalFromScaled (160677323194824563/1000000000000000000:ℚ) (675506835709,678273524577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19220446898379,19280057817367)⟩,⟨powerIntervalFromScaled (348828598184675437/1000000000000000000:ℚ) (2117583566214,2122575099509), powerIntervalFromScaled (95992213086122319/250000000000000000:ℚ) (2439382365471,2444607845642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3790557634518,3807942254227), powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20492965370234,20562769448441), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20632659800442,20703606296088)⟩,⟨powerIntervalFromScaled (240462973701433291/500000000000000000:ℚ) (3399416473777,3404984194651), powerIntervalFromScaled (257606617860919829/500000000000000000:ℚ) (3762599251078,3768181630903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60440280071/51394944000:ℚ) (14078513761175,14101355790524), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14193211839664,14216786660913)⟩,⟨powerIntervalFromScaled (66734363897830171/500000000000000000:ℚ) (513886780059,516205575566), powerIntervalFromScaled (80259606751516709/500000000000000000:ℚ) (674527322520,677291490220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19220446898379,19280057817367), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859)⟩,⟨powerIntervalFromScaled (176837050108683291/500000000000000000:ℚ) (2161081530899,2166108793831), powerIntervalFromScaled (194582697849469829/500000000000000000:ℚ) (2488198531973,2493453647671)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522), powerIntervalFromScaled (83/128:ℚ) (3991723218542,4009052457765)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20632659800442,20703606296088), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20772853568249,20844951108393)⟩,⟨powerIntervalFromScaled (96695828686899743/200000000000000000:ℚ) (3426050312662,3431621035727), powerIntervalFromScaled (103616511504318439/200000000000000000:ℚ) (3793525721221,3799106816650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14193211839664,14216786660913), powerIntervalFromScaled (20302007399/17131648000:ℚ) (14308399611289,14332714802405)⟩,⟨powerIntervalFromScaled (26628214615441561/200000000000000000:ℚ) (512028421730,514341658023), powerIntervalFromScaled (32093130528660257/200000000000000000:ℚ) (674195608633,676958922045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19544752252238,19606923737573)⟩,⟨powerIntervalFromScaled (71687487698419743/200000000000000000:ℚ) (2204118120914,2209179426407), powerIntervalFromScaled (78855964087918439/200000000000000000:ℚ) (2536545900070,2541828933922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3991723218542,4009052457765), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20772853568249,20844951108393), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20913546849966,20986804081024)⟩,⟨powerIntervalFromScaled (242964285491849629/500000000000000000:ℚ) (3451664414685,3457237728702), powerIntervalFromScaled (260423886235318601/500000000000000000:ℚ) (3823407009851,3828986501036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20302007399/17131648000:ℚ) (14308399611289,14332714802405), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644)⟩,⟨powerIntervalFromScaled (66459295633681399/500000000000000000:ℚ) (510767806926,513077266295), powerIntervalFromScaled (80258412356150371/500000000000000000:ℚ) (674512527109,677276656711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19544752252238,19606923737573), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222)⟩,⟨powerIntervalFromScaled (181559219691299629/500000000000000000:ℚ) (2246675710565,2251769425267), powerIntervalFromScaled (199655966545218601/500000000000000000:ℚ) (2584406157217,2589715450373)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (85/128:ℚ) (4198392010100,4215614574370)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20913546849966,20986804081024), powerIntervalFromScaled (4302470131/3023232000:ℚ) (21054739821405,21129165409098)⟩,⟨powerIntervalFromScaled (48827404505946947/100000000000000000:ℚ) (3476248878405,3481824408024), powerIntervalFromScaled (104701734913361449/200000000000000000:ℚ) (3852232156515,3857809764497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14540245058815,14566063812510)⟩,⟨powerIntervalFromScaled (26560297018398551/200000000000000000:ℚ) (510104667539,512412138179), powerIntervalFromScaled (16067291169303053/100000000000000000:ℚ) (675479499598,678246118135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19871913442160,19936694088323)⟩,⟨powerIntervalFromScaled (36771693133756947/100000000000000000:ℚ) (2288737128785,2293861672391), powerIntervalFromScaled (80852308497861449/200000000000000000:ℚ) (2631761432449,2637095383883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4198392010100,4215614574370), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (21054739821405,21129165409098), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21196432657876,21272035287183)⟩,⟨powerIntervalFromScaled (122628845689132483/250000000000000000:ℚ) (3499794178058,3505371582362), powerIntervalFromScaled (5260650601313331/10000000000000000:ℚ) (3879990572820,3885566058076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14540245058815,14566063812510), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14656903145406,14683485136115)⟩,⟨powerIntervalFromScaled (1327899549754669/10000000000000000:ℚ) (510039390708,512346665514), powerIntervalFromScaled (40233523375617517/250000000000000000:ℚ) (677098539603,679869320753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19871913442160,19936694088323), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207)⟩,⟨powerIntervalFromScaled (93058186208007483/250000000000000000:ℚ) (2330285645895,2335439490454), powerIntervalFromScaled (4091284597337331/10000000000000000:ℚ) (2678594284025,2683951349827)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (87/128:ℚ) (4410579757183,4427642903456)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21196432657876,21272035287183), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21338625534197,21415413909303)⟩,⟨powerIntervalFromScaled (15395387600242823/31250000000000000:ℚ) (3522291160692,3527870131726), powerIntervalFromScaled (66064590969613271/125000000000000000:ℚ) (3906672039507,3912245200485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14656903145406,14683485136115), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14774051746519,14801404640818)⟩,⟨powerIntervalFromScaled (16610524886449229/125000000000000000:ℚ) (510573024961,512881900323), powerIntervalFromScaled (5040642126225927/31250000000000000:ℚ) (679372254658,682148871679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20201932940762,20269371613026)⟩,⟨powerIntervalFromScaled (5885401755019849/15625000000000000:ℚ) (2371304961215,2376486630410), powerIntervalFromScaled (51739062266150771/125000000000000000:ℚ) (2724887687842,2730266380480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4410579757183,4427642903456), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21338625534197,21415413909303), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21481318624689,21559301468943)⟩,⟨powerIntervalFromScaled (12367123188489451/25000000000000000:ℚ) (3543731043533,3549311304829), powerIntervalFromScaled (530863478256530273/1000000000000000000:ℚ) (3932266703731,3937837375374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14774051746519,14801404640818), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224)⟩,⟨powerIntervalFromScaled (133084413415369727/1000000000000000000:ℚ) (511707284893,514019559477), powerIntervalFromScaled (4044311280705549/25000000000000000:ℚ) (682303847387,685087971759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20201932940762,20269371613026), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763)⟩,⟨powerIntervalFromScaled (9525391704901951/25000000000000000:ℚ) (2411779191439,2416987259844), powerIntervalFromScaled (418613473138530273/1000000000000000000:ℚ) (2770625026529,2776023914095)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21481318624689,21559301468943), powerIntervalFromScaled (12384391257/8565824000:ℚ) (21768206143029,21848604172029)⟩,⟨powerIntervalFromScaled (484116434204319647/1000000000000000000:ℚ) (3432708670871,3438280095304), powerIntervalFromScaled (547595715912467147/1000000000000000000:ℚ) (4116304131643,4121849561948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15128442669780,15158154493844)⟩,⟨powerIntervalFromScaled (121449251906032853/1000000000000000000:ℚ) (447155679357,449268137877), powerIntervalFromScaled (174846321687180353/1000000000000000000:ℚ) (765113617728,768102184862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120)⟩,⟨powerIntervalFromScaled (372786104116019647/1000000000000000000:ℚ) (2335393431306,2340550799974), powerIntervalFromScaled (440119779321567147/1000000000000000000:ℚ) (2982957982992,2988435908790)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (21768206143029,21848604172029), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22057096597726,22139944933604)⟩,⟨powerIntervalFromScaled (19493883045425741/40000000000000000:ℚ) (3466526000212,3472100685215), powerIntervalFromScaled (551864790796541951/1000000000000000000:ℚ) (4163691174112,4169228062138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15128442669780,15158154493844), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987)⟩,⟨powerIntervalFromScaled (122281427465158049/1000000000000000000:ℚ) (451679033061,453805933125), powerIntervalFromScaled (7065170847570259/40000000000000000:ℚ) (776641053462,779656963782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062)⟩,⟨powerIntervalFromScaled (15230366009573741/40000000000000000:ℚ) (2409386310367,2414592846865), powerIntervalFromScaled (449250511942341951/1000000000000000000:ℚ) (3074618425993,3080123284663)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22057096597726,22139944933604), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22347991365907,22433325282382)⟩,⟨powerIntervalFromScaled (49015620255740751/100000000000000000:ℚ) (3496017544753,3501594664581), powerIntervalFromScaled (555711173480187633/1000000000000000000:ℚ) (4206535377068,4212063837482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15607843379684,15640809101972)⟩,⟨powerIntervalFromScaled (123540444560812367/1000000000000000000:ℚ) (458550277575,460698983559), powerIntervalFromScaled (17883749993149249/100000000000000000:ℚ) (790994678155,794044272233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197)⟩,⟨powerIntervalFromScaled (38839682877630751/100000000000000000:ℚ) (2480959056956,2486209870171), powerIntervalFromScaled (458046256561687633/1000000000000000000:ℚ) (3163755137243,3169282209546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22347991365907,22433325282382), powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714)⟩,⟨powerIntervalFromScaled (492542478336737463/1000000000000000000:ℚ) (3521132821952,3526711717651), powerIntervalFromScaled (111826672185426961/200000000000000000:ℚ) (4244772901104,4250293281021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15607843379684,15640809101972), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585)⟩,⟨powerIntervalFromScaled (25045556317153039/200000000000000000:ℚ) (467811270914,469989119250), powerIntervalFromScaled (181472320285562537/1000000000000000000:ℚ) (808231358186,811320879049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211)⟩,⟨powerIntervalFromScaled (395697908237137463/1000000000000000000:ℚ) (2550004162181,2555294717519), powerIntervalFromScaled (93301124835366961/200000000000000000:ℚ) (3250251882729,3255796866969)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23232715208946,23325719014258)⟩,⟨powerIntervalFromScaled (466550521116374169/1000000000000000000:ℚ) (3250712950441,3256258020720), powerIntervalFromScaled (592080700601443423/1000000000000000000:ℚ) (4618538378354,4623952962057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142)⟩,⟨powerIntervalFromScaled (102511767910156577/1000000000000000000:ℚ) (348294089130,350072144643), powerIntervalFromScaled (212489092138425831/1000000000000000000:ℚ) (1019855965354,1023393380928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539)⟩,⟨powerIntervalFromScaled (374707109035874169/1000000000000000000:ℚ) (2353153157745,2358322647979), powerIntervalFromScaled (509791230329543423/1000000000000000000:ℚ) (3704381901864,3709965650971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23232715208946,23325719014258), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23832577580479,23930873759578)⟩,⟨powerIntervalFromScaled (93588145332637607/200000000000000000:ℚ) (3265000024029,3270547711288), powerIntervalFromScaled (74650033118080621/125000000000000000:ℚ) (4677520746188,4682914345495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142), powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270)⟩,⟨powerIntervalFromScaled (13454967535769379/125000000000000000:ℚ) (374275933704,376145579712), powerIntervalFromScaled (44231916578842393/200000000000000000:ℚ) (1081782054447,1085437212554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668)⟩,⟨powerIntervalFromScaled (77271820089597607/200000000000000000:ℚ) (2461797651168,2467036921621), powerIntervalFromScaled (65700209906705621/125000000000000000:ℚ) (3874954214979,3880530107801)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23832577580479,23930873759578), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24440489622568,24544222846341)⟩,⟨powerIntervalFromScaled (467613843592305501/1000000000000000000:ℚ) (3261638851534,3267185931669), powerIntervalFromScaled (600600791631964279/1000000000000000000:ℚ) (4716830911890,4722209898550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893)⟩,⟨powerIntervalFromScaled (114502774712835721/1000000000000000000:ℚ) (409974880871,411965928285), powerIntervalFromScaled (231561773651294499/1000000000000000000:ℚ) (1157606928200,1161398945790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215)⟩,⟨powerIntervalFromScaled (396640632685705501/1000000000000000000:ℚ) (2558963684418,2564259187208), powerIntervalFromScaled (540046588019364279/1000000000000000000:ℚ) (4032936475946,4038494920732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24440489622568,24544222846341), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25056461912430,25165778021409)⟩,⟨powerIntervalFromScaled (232780225650639277/500000000000000000:ℚ) (3240550342605,3246093493435), powerIntervalFromScaled (120454295439814139/200000000000000000:ℚ) (4736182789190,4741554399529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863)⟩,⟨powerIntervalFromScaled (24622298571105861/200000000000000000:ℚ) (456205474166,458346756635), powerIntervalFromScaled (121852457584110723/500000000000000000:ℚ) (1248184091384,1252129737689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179)⟩,⟨powerIntervalFromScaled (202771538683039277/500000000000000000:ℚ) (2644067474411,2649407621081), powerIntervalFromScaled (110623203735214139/200000000000000000:ℚ) (4177612908605,4183147131166)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25056461912430,25165778021409), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26312628991169,26433553016399)⟩,⟨powerIntervalFromScaled (393833779008516383/1000000000000000000:ℚ) (2532317511921,2537598160289), powerIntervalFromScaled (66600211560848253/100000000000000000:ℚ) (5493065274512,5498058879480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345)⟩,⟨powerIntervalFromScaled (7998648409691747/100000000000000000:ℚ) (241612425263,242980605904), powerIntervalFromScaled (325535612530183617/1000000000000000000:ℚ) (1912504814576,1917309131867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480)⟩,⟨powerIntervalFromScaled (345120443281716383/1000000000000000000:ℚ) (2084488226528,2089451667877), powerIntervalFromScaled (64071063151658253/100000000000000000:ℚ) (5188388805018,5193554911926)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26312628991169,26433553016399), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (187941449558337231/500000000000000000:ℚ) (2364044680957,2369221504260), powerIntervalFromScaled (662251553534164861/1000000000000000000:ℚ) (5447531575872,5452552624852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (181868363566462769/500000000000000000:ℚ) (2252316446998,2257414364986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (175412650469987231/500000000000000000:ℚ) (2135473466353,2140479857212), powerIntervalFromScaled (662251553534164861/1000000000000000000:ℚ) (5447531575872,5452552624852)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T14Pack4Fast.wy smallRowParametersB1T14Pack4Fast.wz smallRowParametersB1T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8575055273129/8000000000000:ℚ),(3229359273129/8000000000000:ℚ),(-76913/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1060793486069542591/1000000000000000000:ℚ) (10907390583498,10908829745883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1038068842458,1049220092210), powerIntervalFromScaled (379754819/3212184000:ℚ) (108175797037,110510380688)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (973190406287842591/1000000000000000000:ℚ) (9607366718874,9607950402091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (12240313/200761500:ℚ) (26572819285,27326657473)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1060793486069542591/1000000000000000000:ℚ) (10907390583498,10908829745883)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB1T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907), powerIntervalFromScaled (1530954473/12848736000:ℚ) (109985634525,112350483561)⟩,⟨powerIntervalFromScaled (855228928765490937/1000000000000000000:ℚ) (7941342712460,7944119544878), powerIntervalFromScaled (493354960624860959/500000000000000000:ℚ) (9804731410586,9805024671006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (108175797037,110510380688), powerIntervalFromScaled (3002232961/12848736000:ℚ) (458561979643,465277663325)⟩,⟨powerIntervalFromScaled (819936210789090937/1000000000000000000:ℚ) (7463070408004,7466383389212), powerIntervalFromScaled (487949697987360959/500000000000000000:ℚ) (9646810457487,9647336586084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (26572819285,27326657473), powerIntervalFromScaled (306312941/1606092000:ℚ) (298151668207,303133053599)⟩,⟨powerIntervalFromScaled (836150671761690937/1000000000000000000:ℚ) (7681615640216,7684689218093), powerIntervalFromScaled (492029846874960959/500000000000000000:ℚ) (9765940438761,9766291259150)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (109985634525,112350483561), powerIntervalFromScaled (1515040877/8565824000:ℚ) (254114257214,258554725748)⟩,⟨powerIntervalFromScaled (191894399046312283/200000000000000000:ℚ) (9408422397038,9409292612259), powerIntervalFromScaled (63807006927939339/62500000000000000:ℚ) (10309275514104,10309752511296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (458561979643,465277663325), powerIntervalFromScaled (7487679607/25697472000:ℚ) (732231697388,741316994802)⟩,⟨powerIntervalFromScaled (182239153665232283/200000000000000000:ℚ) (8719073064592,8720885942146), powerIntervalFromScaled (61628404770951839/62500000000000000:ℚ) (9795133162695,9795440687147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (298151668207,303133053599), powerIntervalFromScaled (821016319/3212184000:ℚ) (554637098081,562255097063)⟩,⟨powerIntervalFromScaled (185820391620012283/200000000000000000:ℚ) (8972790634243,8974265829882), powerIntervalFromScaled (62630969217426839/62500000000000000:ℚ) (10030854780033,10030901721348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (254114257214,258554725748), powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712)⟩,⟨powerIntervalFromScaled (983871201244423191/1000000000000000000:ℚ) (9763183386904,9763538289473), powerIntervalFromScaled (41703977417905879/40000000000000000:ℚ) (10633187427902,10634179124937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (732231697388,741316994802), powerIntervalFromScaled (747574441/2141456000:ℚ) (1074098260607,1085461840490)⟩,⟨powerIntervalFromScaled (922243927966623191/1000000000000000000:ℚ) (8875341005543,8876947202800), powerIntervalFromScaled (39791507657209879/40000000000000000:ℚ) (9923269008140,9923384940164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (554637098081,562255097063), powerIntervalFromScaled (257351689/803046000:ℚ) (895916616090,906170094171)⟩,⟨powerIntervalFromScaled (940173102598523191/1000000000000000000:ℚ) (9130826861039,9132086208132), powerIntervalFromScaled (40501886054437879/40000000000000000:ℚ) (10185201429037,10185485346469)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712), powerIntervalFromScaled (265487967/1007744000:ℚ) (591388120013,599329492972)⟩,⟨powerIntervalFromScaled (40289792885564441/40000000000000000:ℚ) (10106803862136,10106966963765), powerIntervalFromScaled (518240474284560369/500000000000000000:ℚ) (10541479556704,10542323985196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1074098260607,1085461840490), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1271083698423,1283511436097)⟩,⟨powerIntervalFromScaled (37553065113064441/40000000000000000:ℚ) (9111559111611,9112844998133), powerIntervalFromScaled (487657326974110369/500000000000000000:ℚ) (9638292033277,9638830612308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (895916616090,906170094171), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1099106002879,1110613576247)⟩,⟨powerIntervalFromScaled (38244656552464441/40000000000000000:ℚ) (9359963901462,9360902949754), powerIntervalFromScaled (496566409199960369/500000000000000000:ℚ) (9898947209482,9899099701830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (591388120013,599329492972), powerIntervalFromScaled (7511550001/25697472000:ℚ) (737189297060,746312352145)⟩,⟨powerIntervalFromScaled (10074046276054507/10000000000000000:ℚ) (10109163826299,10109330551317), powerIntervalFromScaled (518060389492934951/500000000000000000:ℚ) (10536089039743,10536924849574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1271083698423,1283511436097), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1485664210630,1499086509938)⟩,⟨powerIntervalFromScaled (9321272118261507/10000000000000000:ℚ) (9015886804059,9017303553211), powerIntervalFromScaled (484075610572434951/500000000000000000:ℚ) (9534132998194,9534822889756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1099106002879,1110613576247), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1324341679719,1337031245691)⟩,⟨powerIntervalFromScaled (9483327382508507/10000000000000000:ℚ) (9247868902504,9248965717175), powerIntervalFromScaled (492674495349634951/500000000000000000:ℚ) (9784805503484,9785128360044)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (737189297060,746312352145), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340)⟩,⟨powerIntervalFromScaled (492777817134065363/500000000000000000:ℚ) (9787830212008,9788148579892), powerIntervalFromScaled (104024206865613667/100000000000000000:ℚ) (10597823529882,10598758294887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1485664210630,1499086509938), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1968225672365,1983374510681)⟩,⟨powerIntervalFromScaled (448187346617015363/500000000000000000:ℚ) (8510847395166,8512929066156), powerIntervalFromScaled (96539457729913667/100000000000000000:ℚ) (9494147424819,9494894946924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1324341679719,1337031245691), powerIntervalFromScaled (144618763/321218400:ℚ) (1841871649662,1856628962456)⟩,⟨powerIntervalFromScaled (454524624028265363/500000000000000000:ℚ) (8688815849850,8690668257770), powerIntervalFromScaled (98152683039023667/100000000000000000:ℚ) (9728913548904,9729319093970)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340), powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010)⟩,⟨powerIntervalFromScaled (228624326963129207/250000000000000000:ℚ) (8765677317216,8767428996414), powerIntervalFromScaled (509836683530662769/500000000000000000:ℚ) (10290871367460,10291319580598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1968225672365,1983374510681), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (465433716381862769/500000000000000000:ℚ) (8997932588299,8999373724737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1841871649662,1856628962456), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (471751417517012769/500000000000000000:ℚ) (9178530735876,9179724110872)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743)⟩,⟨powerIntervalFromScaled (6617325266257/10000000000000:ℚ) (5441239935315,5446264731128), powerIntervalFromScaled (39621773907691559/40000000000000000:ℚ) (9860942761642,9861152200682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (306420629/377904000:ℚ) (6411289726798,6424747114832)⟩,⟨powerIntervalFromScaled (303259555323/625000000000:ℚ) (3444199162495,3449771751242), powerIntervalFromScaled (34924948019339559/40000000000000000:ℚ) (8187467801512,8189951544804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (674132563/803046000:ℚ) (6900655562831,6912741261501)⟩,⟨powerIntervalFromScaled (4364158738499/10000000000000:ℚ) (2946030828579,2951496703650), powerIntervalFromScaled (34924948019339559/40000000000000000:ℚ) (8187467801512,8189951544804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491)⟩,⟨powerIntervalFromScaled (13390886567274121/40000000000000000:ℚ) (1993021850820,1997903465429), powerIntervalFromScaled (924641916133709063/1000000000000000000:ℚ) (8909376463699,8910937090328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6411289726798,6424747114832), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781)⟩,⟨powerIntervalFromScaled (3874507654114121/40000000000000000:ℚ) (320377491923,322053839275), powerIntervalFromScaled (747787050198609063/1000000000000000000:ℚ) (6515639664896,6519874444275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6900655562831,6912741261501), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (698850466595309063/1000000000000000000:ℚ) (5897021669574,5901747276280)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639)⟩,⟨powerIntervalFromScaled (22130677369257409/1000000000000000000:ℚ) (36360681015,36671766679), powerIntervalFromScaled (890303810829662537/1000000000000000000:ℚ) (8426024209807,8428213175430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (652195798482862537/1000000000000000000:ℚ) (5326052993516,5331144423904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527434020030442591/1000000000000000000:ℚ) (3894881696674,3900455918925)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054)⟩,⟨powerIntervalFromScaled (70898680318956577/1000000000000000000:ℚ) (202263210393,203463418070), powerIntervalFromScaled (307754710817160723/500000000000000000:ℚ) (4890417532077,4895726107853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953), powerIntervalFromScaled (5944789937/4282912000:ℚ) (19973695918043,20039293562974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (157745105023660723/500000000000000000:ℚ) (1826158379468,1830874076665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23138079218890,23230254798588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (582534279034443423/1000000000000000000:ℚ) (4509199414991,4514649866575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (294909695660212769/500000000000000000:ℚ) (4592562630738,4597986094559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (19973695918043,20039293562974), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23640951256279,23737548849002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39640169886878253/100000000000000000:ℚ) (2556691934768,2561986187609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23138079218890,23230254798588), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (29213960944387231/500000000000000000:ℚ) (152082892596,153051513520), powerIntervalFromScaled (79607584659608253/100000000000000000:ℚ) (7145184166423,7148827982890)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB1T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3086940199399,3104102846981)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323861129618743423/1000000000000000000:ℚ) (1898022681987,1902812556341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1038068842458,1049220092210), powerIntervalFromScaled (49037531/100380750:ℚ) (2189886962801,2205631301506)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (411081914929843423/1000000000000000000:ℚ) (2697466344751,2702832372396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (322836769/535364000:ℚ) (3422218348048,3439571780108)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171978589005512769/500000000000000000:ℚ) (2074140659877,2079095154924)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3086940199399,3104102846981), powerIntervalFromScaled (19124323/30232320:ℚ) (3787589813642,3804974879923)⟩,⟨powerIntervalFromScaled (132625853753737463/1000000000000000000:ℚ) (509110636025,511415123147), powerIntervalFromScaled (100662262666972319/250000000000000000:ℚ) (2616303600993,2621629646704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2189886962801,2205631301506), powerIntervalFromScaled (120138137/214145600:ℚ) (2936432915183,2953455054407)⟩,⟨powerIntervalFromScaled (217777836305337463/1000000000000000000:ℚ) (1057489552805,1061099182339), powerIntervalFromScaled (123088593581922319/250000000000000000:ℚ) (3519150950900,3524729716364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3422218348048,3439571780108), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4353432305320,4370543219918)⟩,⟨powerIntervalFromScaled (76069019754237463/1000000000000000000:ℚ) (224375048151,225670951180), powerIntervalFromScaled (92280308950747319/250000000000000000:ℚ) (2301631913103,2306765671953)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3787589813642,3804974879923), powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657)⟩,⟨powerIntervalFromScaled (251258407727392207/1000000000000000000:ℚ) (1305622337231,1309660181722), powerIntervalFromScaled (489509415702642591/1000000000000000000:ℚ) (3489220151956,3494796744171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2936432915183,2953455054407), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (327704238011092207/1000000000000000000:ℚ) (1931313167388,1936135993786), powerIntervalFromScaled (574625105548542591/1000000000000000000:ℚ) (4419252947855,4424729896126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4353432305320,4370543219918), powerIntervalFromScaled (120138137/160609200:ℚ) (5403687247460,5419398669897)⟩,⟨powerIntervalFromScaled (167441752103392207/1000000000000000000:ℚ) (717838387416,720712010765), powerIntervalFromScaled (432925166534842591/1000000000000000000:ℚ) (2911364885803,2916818809133)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4981460319026,4997861743914)⟩,⟨powerIntervalFromScaled (366677802730190937/1000000000000000000:ℚ) (2279210517199,2284328181832), powerIntervalFromScaled (475796140478329217/1000000000000000000:ℚ) (3346107056615,3351667815045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4275066280131,4292236940956)⟩,⟨powerIntervalFromScaled (437240283025990937/1000000000000000000:ℚ) (2954237211904,2959705825412), powerIntervalFromScaled (552288548752629217/1000000000000000000:ℚ) (4168404425758,4173940419273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5403687247460,5419398669897), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5973918624548,5988453520099)⟩,⟨powerIntervalFromScaled (267618625111690937/1000000000000000000:ℚ) (1432837907404,1437066517046), powerIntervalFromScaled (391858882509929217/1000000000000000000:ℚ) (2513623150122,2518893123242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4981460319026,4997861743914), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490)⟩,⟨powerIntervalFromScaled (9681105140488281/25000000000000000:ℚ) (2470114707120,2475359015436), powerIntervalFromScaled (244285471887910959/500000000000000000:ℚ) (3479364868311,3484940659879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4275066280131,4292236940956), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4780473890513,4797145378279)⟩,⟨powerIntervalFromScaled (11272263158515781/25000000000000000:ℚ) (3091176260145,3096685538309), powerIntervalFromScaled (279605173832660959/500000000000000000:ℚ) (4245634384829,4251154576660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5973918624548,5988453520099), powerIntervalFromScaled (878544601/1070728000:ℚ) (6574450612168,6587469549761)⟩,⟨powerIntervalFromScaled (6796452729810781/25000000000000000:ℚ) (1466418970187,1470695008423), powerIntervalFromScaled (194662556611810959/500000000000000000:ℚ) (2489703833665,2494959839959)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5643427509746,5658677171714)⟩,⟨powerIntervalFromScaled (83891950126992283/200000000000000000:ℚ) (2778884706212,2784287118085), powerIntervalFromScaled (9373431852657429/20000000000000000:ℚ) (3272519172886,3278068199318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4780473890513,4797145378279), powerIntervalFromScaled (3101375929/4282912000:ℚ) (5044386475938,5060695421835)⟩,⟨powerIntervalFromScaled (95851585124572283/200000000000000000:ℚ) (3382052524365,3387618117663), powerIntervalFromScaled (10648330482985429/20000000000000000:ℚ) (3949234410738,3954803292738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6574450612168,6587469549761), powerIntervalFromScaled (431016251/513949440:ℚ) (6886131081796,6898259902275)⟩,⟨powerIntervalFromScaled (59100295515772283/200000000000000000:ℚ) (1658212035060,1662737324820), powerIntervalFromScaled (7060377039675429/20000000000000000:ℚ) (2155182768318,2160205264443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5643427509746,5658677171714), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436)⟩,⟨powerIntervalFromScaled (21017490143497179/50000000000000000:ℚ) (2787580152947,2792986234813), powerIntervalFromScaled (29222995207808089/62500000000000000:ℚ) (3261166765940,3266713760383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (5044386475938,5060695421835), powerIntervalFromScaled (190739977/256974720:ℚ) (5315802141068,5331670408536)⟩,⟨powerIntervalFromScaled (23801918857997179/50000000000000000:ℚ) (3348618301970,3354179417136), powerIntervalFromScaled (32967001669108089/62500000000000000:ℚ) (3895295383187,3900869569116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6886131081796,6898259902275), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7205447994659,7216596085818)⟩,⟨powerIntervalFromScaled (14377290471587179/50000000000000000:ℚ) (1592832455211,1597276772186), powerIntervalFromScaled (21456097882495589/62500000000000000:ℚ) (2068280590358,2073229984174)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6109037916377,6123255521740)⟩,⟨powerIntervalFromScaled (418464559841623191/1000000000000000000:ℚ) (2769172448903,2774570712813), powerIntervalFromScaled (463703911166889277/1000000000000000000:ℚ) (3221521424668,3227060851299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5315802141068,5331670408536), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5594743178718,5610090558173)⟩,⟨powerIntervalFromScaled (469781056198323191/1000000000000000000:ℚ) (3283943956940,3289494968003), powerIntervalFromScaled (519503237472989277/1000000000000000000:ℚ) (3808868365935,3814448682073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7205447994659,7216596085818), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7532420970329,7542495869710)⟩,⟨powerIntervalFromScaled (276540525044623191/1000000000000000000:ℚ) (1503797941309,1508125399604), powerIntervalFromScaled (330538652113889277/1000000000000000000:ℚ) (1955984905872,1960831590259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6109037916377,6123255521740), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715)⟩,⟨powerIntervalFromScaled (413826987760658883/1000000000000000000:ℚ) (2724057998490,2729436314088), powerIntervalFromScaled (18284282781253879/40000000000000000:ℚ) (3154198339328,3159723214263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5594743178718,5610090558173), powerIntervalFromScaled (1557/2000:ℚ) (5881231407640,5895975655721)⟩,⟨powerIntervalFromScaled (460507933660058883/1000000000000000000:ℚ) (3188848262822,3194380896596), powerIntervalFromScaled (20341461731889879/40000000000000000:ℚ) (3690951677591,3696535546380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7532420970329,7542495869710), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7867069266436,7875976691771)⟩,⟨powerIntervalFromScaled (262507830055058883/1000000000000000000:ℚ) (1392689285936,1396859619684), powerIntervalFromScaled (12590750565445879/40000000000000000:ℚ) (1820006628188,1824715778482)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828)⟩,⟨powerIntervalFromScaled (15261616834140441/40000000000000000:ℚ) (2416676629688,2421887822172), powerIntervalFromScaled (230171500790284951/500000000000000000:ℚ) (3187165034835,3192697304949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5881231407640,5895975655721), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6476934468786,6490217775449)⟩,⟨powerIntervalFromScaled (16726239755656441/40000000000000000:ℚ) (2766163316128,2771560284401), powerIntervalFromScaled (253568225111584951/500000000000000000:ℚ) (3675983550394,3681567465222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7867069266436,7875976691771), powerIntervalFromScaled (397992053/428291200:ℚ) (8559467123808,8565749620633)⟩,⟨powerIntervalFromScaled (8424112374920441/40000000000000000:ℚ) (1006540051791,1010051414332), powerIntervalFromScaled (154276332171784951/500000000000000000:ℚ) (1767279634669,1771931364914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151)⟩,⟨powerIntervalFromScaled (178886227643515363/500000000000000000:ℚ) (2198093647688,2203150265091), powerIntervalFromScaled (42954892107773667/100000000000000000:ℚ) (2877961436176,2883403250624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6476934468786,6490217775449), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7103077158523,7114547056720)⟩,⟨powerIntervalFromScaled (191628719315065363/500000000000000000:ℚ) (2432723606878,2437944930368), powerIntervalFromScaled (46626755148353667/100000000000000000:ℚ) (3247807354113,3253351880528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8559467123808,8565749620633), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9282788900213,9286048215607)⟩,⟨powerIntervalFromScaled (83053661370715363/500000000000000000:ℚ) (709422220397,712274893175), powerIntervalFromScaled (25801428598133667/100000000000000000:ℚ) (1357694097285,1361812202927)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (195907827603362769/500000000000000000:ℚ) (2513214459009,2518484196398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7103077158523,7114547056720), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (208691142073962769/500000000000000000:ℚ) (2758622732379,2764016432088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9282788900213,9286048215607), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (7848905442579207/250000000000000000:ℚ) (60881419541,61354309602), powerIntervalFromScaled (99705554989462769/500000000000000000:ℚ) (928703335535,932056932371)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869)⟩,⟨powerIntervalFromScaled (413024425131/10000000000000:ℚ) (91209497897,91861620240), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3002886340417/10000000000000:ℚ) (1697958205357,1702530797388)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11510637527315,11518314927781)⟩,⟨powerIntervalFromScaled (1421505842114121/40000000000000000:ℚ) (73082138007,73629394989), powerIntervalFromScaled (138626850962676809/1000000000000000000:ℚ) (543425413684,545831224263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343), powerIntervalFromScaled (473147337/428291200:ℚ) (12338796321604,12351092316790)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (74581151710176809/1000000000000000000:ℚ) (217936551230,219204947692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15193175385057,15223322394777)⟩,⟨powerIntervalFromScaled (200991084204623191/1000000000000000000:ℚ) (939569320555,942945518692), powerIntervalFromScaled (13398524025869879/40000000000000000:ℚ) (1994697519754,1999580689863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11510637527315,11518314927781), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541)⟩,⟨powerIntervalFromScaled (260518515398161/62500000000000000:ℚ) (3104394177,3142660949), powerIntervalFromScaled (23797755892427717/200000000000000000:ℚ) (433867579737,435937208466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12338796321604,12351092316790), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13208617439281,13226049556151)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6195976869664339/62500000000000000:ℚ) (331519655585,333237023845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15193175385057,15223322394777), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16161992620614,16198807021717)⟩,⟨powerIntervalFromScaled (49853001262412283/200000000000000000:ℚ) (1290383519536,1294397284350), powerIntervalFromScaled (24775711029451839/62500000000000000:ℚ) (2556783935465,2562078238986)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12524605190747,12537974474091)⟩,⟨powerIntervalFromScaled (7432788456239041/500000000000000000:ℚ) (20226335344,20417537272), powerIntervalFromScaled (78084634459872699/1000000000000000000:ℚ) (233192804913,234525924101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13208617439281,13226049556151), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13655229775190,13675406353877)⟩,⟨powerIntervalFromScaled (24615925608127301/1000000000000000000:ℚ) (42536267613,42889982986), powerIntervalFromScaled (49438805533060959/500000000000000000:ℚ) (330248669423,331961387600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16161992620614,16198807021717), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16658227409526,16698565327748)⟩,⟨powerIntervalFromScaled (319953443741427301/1000000000000000000:ℚ) (1864364242304,1869119899044), powerIntervalFromScaled (200596754226610959/500000000000000000:ℚ) (2602375504082,2607694307759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12524605190747,12537974474091), powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071)⟩,⟨powerIntervalFromScaled (2965801320202329/500000000000000000:ℚ) (5221597033,5281794590), powerIntervalFromScaled (1807860418919219/25000000000000000:ℚ) (208244325411,209470765486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13655229775190,13675406353877), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14109661418921,14132702007508)⟩,⟨powerIntervalFromScaled (1018701042188281/25000000000000000:ℚ) (89410712929,90052694979), powerIntervalFromScaled (59267946301647671/500000000000000000:ℚ) (431435786190,433497510353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16658227409526,16698565327748), powerIntervalFromScaled (331943657/256974720:ℚ) (17162362961967,17206352751582)⟩,⟨powerIntervalFromScaled (8526195128028281/25000000000000000:ℚ) (2048333602836,2053265443316), powerIntervalFromScaled (212950483505347671/500000000000000000:ℚ) (2842009403532,2847437527732)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (29/64:ℚ) (1867162905251,1882001782658)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13048498394253,13064963980120)⟩,⟨powerIntervalFromScaled (16655994732070783/1000000000000000000:ℚ) (23917348258,24137304570), powerIntervalFromScaled (26330110856430001/500000000000000000:ℚ) (130481910107,131343467402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14109661418921,14132702007508), powerIntervalFromScaled (10161559929/8565824000:ℚ) (14339813662418,14364331536600)⟩,⟨powerIntervalFromScaled (35522341431769999/500000000000000000:ℚ) (202877437397,204080351275), powerIntervalFromScaled (113280760915929217/1000000000000000000:ℚ) (403542177990,405511711664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17162362961967,17206352751582), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17417397371196,17463261647458)⟩,⟨powerIntervalFromScaled (188157418584069999/500000000000000000:ℚ) (2368049848906,2373229349647), powerIntervalFromScaled (423173772001729217/1000000000000000000:ℚ) (2815226924272,2820644401876)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1867162905251,1882001782658), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13048498394253,13064963980120), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13225640554857,13243175975070)⟩,⟨powerIntervalFromScaled (13930496155250019/1000000000000000000:ℚ) (18379339287,18555776152), powerIntervalFromScaled (12702295057167317/250000000000000000:ℚ) (123778337893,124605599671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10161559929/8565824000:ℚ) (14339813662418,14364331536600), powerIntervalFromScaled (614351017/513949440:ℚ) (14571925727388,14597951312139)⟩,⟨powerIntervalFromScaled (19580586646957683/250000000000000000:ℚ) (234239913826,235577418319), powerIntervalFromScaled (121547037551649981/1000000000000000000:ℚ) (447686441318,449800597975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17417397371196,17463261647458), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17674411568111,17722182919455)⟩,⟨powerIntervalFromScaled (96520179366407683/250000000000000000:ℚ) (2459183638693,2464421316968), powerIntervalFromScaled (433970198283249981/1000000000000000000:ℚ) (2921729173753,2927186735661)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13225640554857,13243175975070), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13404039738320,13422664018128)⟩,⟨powerIntervalFromScaled (11671856388587341/1000000000000000000:ℚ) (14160953975,14302550497), powerIntervalFromScaled (98851541587229/2000000000000000:ℚ) (118843119674,119644780660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14571925727388,14597951312139), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14805999255080,14833563152444)⟩,⟨powerIntervalFromScaled (170405492918971/2000000000000000:ℚ) (265191477541,266655516461), powerIntervalFromScaled (129418057043012659/1000000000000000000:ℚ) (491065435011,493315241541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17674411568111,17722182919455), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17933407065182,17983118244760)⟩,⟨powerIntervalFromScaled (790902661063571/2000000000000000:ℚ) (2547662389510,2552951643852), powerIntervalFromScaled (444373566274612659/1000000000000000000:ℚ) (3025549368675,3031040332873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13404039738320,13422664018128), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (9882401881826867/1000000000000000000:ℚ) (11080526165,11195485735), powerIntervalFromScaled (48512049046409063/1000000000000000000:ℚ) (115619086246,116403855023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14805999255080,14833563152444), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (91683902629590937/1000000000000000000:ℚ) (295453316328,297035734940), powerIntervalFromScaled (136891576289073133/1000000000000000000:ℚ) (533428964639,535805607874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17933407065182,17983118244760), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (404424683639790937/1000000000000000000:ℚ) (2633326982909,2638661727328), powerIntervalFromScaled (454381618952073133/1000000000000000000:ℚ) (3126517922976,3132036185075)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13764612682318,13785472134134)⟩,⟨powerIntervalFromScaled (8564389519757409/1000000000000000000:ℚ) (8972876232,9068870685), powerIntervalFromScaled (48070010412930409/1000000000000000000:ℚ) (114069635360,114846237306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15280037208612,15310770240355)⟩,⟨powerIntervalFromScaled (97763894858169591/1000000000000000000:ℚ) (324780618425,326473245673), powerIntervalFromScaled (143965421102342591/1000000000000000000:ℚ) (574550788539,577045646978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18457347963374,18511037713261)⟩,⟨powerIntervalFromScaled (412998843846769591/1000000000000000000:ℚ) (2716026895069,2721401541202), powerIntervalFromScaled (463992168392942591/1000000000000000000:ℚ) (3224473601483,3230013617042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13764612682318,13785472134134), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417)⟩,⟨powerIntervalFromScaled (7720010810519273/1000000000000000000:ℚ) (7699968617,7784151173), powerIntervalFromScaled (12025398409787401/250000000000000000:ℚ) (114180118972,114957304312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15280037208612,15310770240355), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15520004862392,15552369064828)⟩,⟨powerIntervalFromScaled (25860214747562599/250000000000000000:ℚ) (352956804034,354751507491), powerIntervalFromScaled (150637482030580727/1000000000000000000:ℚ) (614225520431,616830183929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18457347963374,18511037713261), powerIntervalFromScaled (1017399767/755808000:ℚ) (18722296343493,18778025160450)⟩,⟨powerIntervalFromScaled (105292983616612599/250000000000000000:ℚ) (2795619799460,2801029237913), powerIntervalFromScaled (473203091592780727/1000000000000000000:ℚ) (3319263145907,3324819911965)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14130224194237,14153396045606)⟩,⟨powerIntervalFromScaled (735139570226059/100000000000000000:ℚ) (7164248692,7243366506), powerIntervalFromScaled (9721736803851373/200000000000000000:ℚ) (115958709218,116745263831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15520004862392,15552369064828), powerIntervalFromScaled (125027083/100774400:ℚ) (15761940435080,15795967108130)⟩,⟨powerIntervalFromScaled (21742596747568627/200000000000000000:ℚ) (379789321839,381678043740), powerIntervalFromScaled (15690571055013941/100000000000000000:ℚ) (652266219648,654972500098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18722296343493,18778025160450), powerIntervalFromScaled (34824463141/25697472000:ℚ) (18989231981997,19047033269183)⟩,⟨powerIntervalFromScaled (85788426369588627/200000000000000000:ℚ) (2871971217218,2877410798181), powerIntervalFromScaled (48201232665543941/100000000000000000:ℚ) (3410740943693,3416309979610)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14130224194237,14153396045606), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205)⟩,⟨powerIntervalFromScaled (233144252175587/31250000000000000:ℚ) (7321684959,7402297355), powerIntervalFromScaled (49593116350588269/1000000000000000000:ℚ) (119436674459,120241430711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15761940435080,15795967108130), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16005845514275,16041566129799)⟩,⟨powerIntervalFromScaled (113578507733711731/1000000000000000000:ℚ) (405106507100,407081286833), powerIntervalFromScaled (5086503612180663/31250000000000000:ℚ) (688502487337,691302422496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (18989231981997,19047033269183), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19258156346114,19318063667032)⟩,⟨powerIntervalFromScaled (436307662425411731/1000000000000000000:ℚ) (2944954208993,2950419722229), powerIntervalFromScaled (3831389604008447/7812500000000000:ℚ) (3498768734316,3504346061990)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14500881164964,14526443385564)⟩,⟨powerIntervalFromScaled (8049688908468637/1000000000000000000:ℚ) (8189499139,8278259728), powerIntervalFromScaled (51056677648639571/1000000000000000000:ℚ) (124668054415,125499899208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16005845514275,16041566129799), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16251721677286,16289167878096)⟩,⟨powerIntervalFromScaled (118035716825660429/1000000000000000000:ℚ) (428755185736,430808172414), powerIntervalFromScaled (168222760344731363/1000000000000000000:ℚ) (722778943550,725664795544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19258156346114,19318063667032), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19529070894364,19591117972017)⟩,⟨powerIntervalFromScaled (443266800009560429/1000000000000000000:ℚ) (3014449103144,3019936757411), powerIntervalFromScaled (498417769736831363/1000000000000000000:ℚ) (3583215348462,3588797471994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14500881164964,14526443385564), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14688103830139,14714890703936)⟩,⟨powerIntervalFromScaled (9120579270335657/1000000000000000000:ℚ) (9844834153,9948757566), powerIntervalFromScaled (53001109645150773/1000000000000000000:ℚ) (131728782800,132596660365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16251721677286,16289167878096), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16499570491279,16538774090164)⟩,⟨powerIntervalFromScaled (122082941587049227/1000000000000000000:ℚ) (450598818940,452722276535), powerIntervalFromScaled (173267759352464343/1000000000000000000:ℚ) (754953997001,757918246636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19529070894364,19591117972017), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19801977076672,19866197792727)⟩,⟨powerIntervalFromScaled (449817863294849227/1000000000000000000:ℚ) (3080343255964,3085849657927), powerIntervalFromScaled (506010129608764343/1000000000000000000:ℚ) (3663956476328,3669540361186)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14688103830139,14714890703936), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14876590410066,14904621704535)⟩,⟨powerIntervalFromScaled (10675202964743613/1000000000000000000:ℚ) (12415300917,12541944848), powerIntervalFromScaled (55428111093481241/1000000000000000000:ℚ) (140715354934,141628262489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16499570491279,16538774090164), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16749393513408,16790386492174)⟩,⟨powerIntervalFromScaled (125718555020518759/1000000000000000000:ℚ) (470516050207,472702357021), powerIntervalFromScaled (177901275799156387/1000000000000000000:ℚ) (784898843917,787934181651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19801977076672,19866197792727), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20076876334469,20143304728440)⟩,⟨powerIntervalFromScaled (455959213559818759/1000000000000000000:ℚ) (3142530840327,3148052973021), powerIntervalFromScaled (513193099425756387/1000000000000000000:ℚ) (3740874461801,3746457513522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14876590410066,14904621704535), powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597)⟩,⟨powerIntervalFromScaled (12715429051624499/1000000000000000000:ℚ) (16066071704,16223611481), powerIntervalFromScaled (58339339900307793/1000000000000000000:ℚ) (151743167846,152710143020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16749393513408,16790386492174), powerIntervalFromScaled (826156537/642436800:ℚ) (17001192290954,17044006799474)⟩,⟨powerIntervalFromScaled (128940970433892207/1000000000000000000:ℚ) (488399559532,490641203274), powerIntervalFromScaled (182121519036075501/1000000000000000000:ℚ) (812496649409,815595963610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20076876334469,20143304728440), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20353770100805,20422440369230)⟩,⟨powerIntervalFromScaled (461689252539992207/1000000000000000000:ℚ) (3200912659723,3206447860590), powerIntervalFromScaled (519964876011675501/1000000000000000000:ℚ) (3813858119800,3819438162279)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15449642020540,15481526087479)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42361305660400371/500000000000000000:ℚ) (262991762154,264446997964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17001192290954,17044006799474), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17510723252837,17557277938076)⟩,⟨powerIntervalFromScaled (54381221627099629/500000000000000000:ℚ) (380044025946,381933626146), powerIntervalFromScaled (52922716103847319/250000000000000000:ℚ) (1014214136434,1017740546038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20353770100805,20422440369230), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20913546849966,20986804081024)⟩,⟨powerIntervalFromScaled (222010112119649629/500000000000000000:ℚ) (3022004114177,3027494027960), powerIntervalFromScaled (138660869677547319/250000000000000000:ℚ) (4194628369622,4200159238874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15449642020540,15481526087479), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958)⟩,⟨powerIntervalFromScaled (430286009438551/200000000000000000:ℚ) (1171161835,1187352572), powerIntervalFromScaled (2355335595653049/25000000000000000:ℚ) (307546165197,309174540529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17510723252837,17557277938076), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18028175562635,18078601017679)⟩,⟨powerIntervalFromScaled (2797367485089451/25000000000000000:ℚ) (396285640344,398230717578), powerIntervalFromScaled (43690447084981449/200000000000000000:ℚ) (1062319871000,1065938620360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20913546849966,20986804081024), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21481318624689,21559301468943)⟩,⟨powerIntervalFromScaled (11304426477911951/25000000000000000:ℚ) (3104185288070,3109697944084), powerIntervalFromScaled (113304456110261449/200000000000000000:ℚ) (4327710732420,4333211796718)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16231456121303,16268759421227)⟩,⟨powerIntervalFromScaled (10388759167732853/1000000000000000000:ℚ) (11927418688,12049818576), powerIntervalFromScaled (4226896363298259/40000000000000000:ℚ) (364237093405,366071687058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18028175562635,18078601017679), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18553561256242,18607989385734)⟩,⟨powerIntervalFromScaled (4533760723849741/40000000000000000:ℚ) (403874361445,405845009884), powerIntervalFromScaled (223534237282967147/1000000000000000000:ℚ) (1098945872234,1102632697589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21481318624689,21559301468943), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22057096597726,22139944933604)⟩,⟨powerIntervalFromScaled (18346332972065741/40000000000000000:ℚ) (3169988299233,3175516781104), powerIntervalFromScaled (576729792069967147/1000000000000000000:ℚ) (4443131399064,4448601581495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16231456121303,16268759421227), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953)⟩,⟨powerIntervalFromScaled (20609508362712367/1000000000000000000:ℚ) (32737653832,33022999262), powerIntervalFromScaled (119111046123662537/1000000000000000000:ℚ) (434524848350,436596609971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18553561256242,18607989385734), powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636)⟩,⟨powerIntervalFromScaled (113099467370237463/1000000000000000000:ℚ) (402590635308,404556973423), powerIntervalFromScaled (226924268205587633/1000000000000000000:ℚ) (1123598753180,1127330351975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22057096597726,22139944933604), powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714)⟩,⟨powerIntervalFromScaled (463453001518637463/1000000000000000000:ℚ) (3218952449744,3224491360553), powerIntervalFromScaled (585253319113387633/1000000000000000000:ℚ) (4540255821312,4545696489613)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38466498664642393/200000000000000000:ℚ) (880523856242,883774879583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636), powerIntervalFromScaled (527069327/377904000:ℚ) (20177436831654,20244677318432)⟩,⟨powerIntervalFromScaled (10671685625697607/200000000000000000:ℚ) (133039839804,133914343581), powerIntervalFromScaled (283976531018843423/1000000000000000000:ℚ) (1563776224578,1568183256953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23832577580479,23930873759578)⟩,⟨powerIntervalFromScaled (81751677495417607/200000000000000000:ℚ) (2675023869874,2680379217527), powerIntervalFromScaled (652596175133443423/1000000000000000000:ℚ) (5330872885755,5335961603017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424)⟩,⟨powerIntervalFromScaled (21087893659735721/1000000000000000000:ℚ) (33863835253,34157244380), powerIntervalFromScaled (117128824770660723/500000000000000000:ℚ) (1177525864045,1181352561666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20177436831654,20244677318432), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21299901724643,21376366732131)⟩,⟨powerIntervalFromScaled (19627586104939277/500000000000000000:ℚ) (84624732183,85239462308), powerIntervalFromScaled (283815180210964279/1000000000000000000:ℚ) (1562466793179,1566872126113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23832577580479,23930873759578), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25056461912430,25165778021409)⟩,⟨powerIntervalFromScaled (202384623546189277/500000000000000000:ℚ) (2636634498786,2641970913890), powerIntervalFromScaled (662756309138764279/1000000000000000000:ℚ) (5453652461649,5458669854914)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (213938061077762769/500000000000000000:ℚ) (2861457300892,2866892915824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21299901724643,21376366732131), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23640951256279,23737548849002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39640169886878253/100000000000000000:ℚ) (2556691934768,2561986187609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25056461912430,25165778021409), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (125133095621387231/500000000000000000:ℚ) (1298030017936,1302055899366), powerIntervalFromScaled (79607584659608253/100000000000000000:ℚ) (7145184166423,7148827982890)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T15Pack4Fast.wy smallRowParametersB1T15Pack4Fast.wz smallRowParametersB1T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8684994273129/8000000000000:ℚ),(5323978273129/8000000000000:ℚ),(-359367/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1060793486069542591/1000000000000000000:ℚ) (10907390583498,10908829745883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1038068842458,1049220092210), powerIntervalFromScaled (379754819/3212184000:ℚ) (108175797037,110510380688)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (973190406287842591/1000000000000000000:ℚ) (9607366718874,9607950402091)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907), powerIntervalFromScaled (1530954473/12848736000:ℚ) (109985634525,112350483561)⟩,⟨powerIntervalFromScaled (855228928765490937/1000000000000000000:ℚ) (7941342712460,7944119544878), powerIntervalFromScaled (493354960624860959/500000000000000000:ℚ) (9804731410586,9805024671006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437), powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586)⟩,⟨powerIntervalFromScaled (800042487562990937/1000000000000000000:ℚ) (7197721962217,7201312553884), powerIntervalFromScaled (480864036589110959/500000000000000000:ℚ) (9441047985881,9441871644901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (108175797037,110510380688), powerIntervalFromScaled (3002232961/12848736000:ℚ) (458561979643,465277663325)⟩,⟨powerIntervalFromScaled (819936210789090937/1000000000000000000:ℚ) (7463070408004,7466383389212), powerIntervalFromScaled (487949697987360959/500000000000000000:ℚ) (9646810457487,9647336586084)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (109985634525,112350483561), powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712)⟩,⟨powerIntervalFromScaled (187681711407032283/200000000000000000:ℚ) (9105579276294,9106873386908), powerIntervalFromScaled (42280491908661879/40000000000000000:ℚ) (10850220137695,10851565130760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345)⟩,⟨powerIntervalFromScaled (171428533294372283/200000000000000000:ℚ) (7967548791131,7970294960510), powerIntervalFromScaled (40097501874381879/40000000000000000:ℚ) (10035893945626,10035948567067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (458561979643,465277663325), powerIntervalFromScaled (747574441/2141456000:ℚ) (1074098260607,1085461840490)⟩,⟨powerIntervalFromScaled (175356256751472283/200000000000000000:ℚ) (8238070836718,8240492920875), powerIntervalFromScaled (40886186528189879/40000000000000000:ℚ) (10327746830260,10328252766820)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712), powerIntervalFromScaled (7511550001/25697472000:ℚ) (737189297060,746312352145)⟩,⟨powerIntervalFromScaled (39701861448872441/40000000000000000:ℚ) (9890335179423,9890500595618), powerIntervalFromScaled (524508029773684951/500000000000000000:ℚ) (10729637057612,10730784935889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599)⟩,⟨powerIntervalFromScaled (36003427199056441/40000000000000000:ℚ) (8562832161547,8564847442188), powerIntervalFromScaled (484158366501634951/500000000000000000:ℚ) (9536535494065,9537221914851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1074098260607,1085461840490), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1485664210630,1499086509938)⟩,⟨powerIntervalFromScaled (36690764817700441/40000000000000000:ℚ) (8804865623581,8806565552102), powerIntervalFromScaled (493924882463234951/500000000000000000:ℚ) (9821430326546,9821698736668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (737189297060,746312352145), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340)⟩,⟨powerIntervalFromScaled (492777817134065363/500000000000000000:ℚ) (9787830212008,9788148579892), powerIntervalFromScaled (104024206865613667/100000000000000000:ℚ) (10597823529882,10598758294887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410)⟩,⟨powerIntervalFromScaled (441629556880565363/500000000000000000:ℚ) (8327937875311,8330249298840), powerIntervalFromScaled (94827980212503667/100000000000000000:ℚ) (9247108041609,9248205920138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1485664210630,1499086509938), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1968225672365,1983374510681)⟩,⟨powerIntervalFromScaled (448187346617015363/500000000000000000:ℚ) (8510847395166,8512929066156), powerIntervalFromScaled (96539457729913667/100000000000000000:ℚ) (9494147424819,9494894946924)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340), powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010)⟩,⟨powerIntervalFromScaled (228624326963129207/250000000000000000:ℚ) (8765677317216,8767428996414), powerIntervalFromScaled (509836683530662769/500000000000000000:ℚ) (10290871367460,10291319580598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (458894169442962769/500000000000000000:ℚ) (8812212660933,8813902857775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1968225672365,1983374510681), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (465433716381862769/500000000000000000:ℚ) (8997932588299,8999373724737)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3161493275144,3178712583270)⟩,⟨powerIntervalFromScaled (809818741673/1000000000000:ℚ) (7327734580918,7331190970677), powerIntervalFromScaled (236012399068770793/250000000000000000:ℚ) (9186371623683,9187554119133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708)⟩,⟨powerIntervalFromScaled (1707480747823/2500000000000:ℚ) (5700853570769,5705714745510), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4629620976930,4646469096537)⟩,⟨powerIntervalFromScaled (6630430903463/10000000000000:ℚ) (5457131079625,5462146390635), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3161493275144,3178712583270), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743)⟩,⟨powerIntervalFromScaled (67546152826356333/100000000000000000:ℚ) (5608446965730,5613368477020), powerIntervalFromScaled (34882116041971559/40000000000000000:ℚ) (8172672165584,8175173847779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708), powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553)⟩,⟨powerIntervalFromScaled (54586813598256333/100000000000000000:ℚ) (4097177498866,4102726143252), powerIntervalFromScaled (29808365819487559/40000000000000000:ℚ) (6482559415798,6486822773399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4629620976930,4646469096537), powerIntervalFromScaled (306420629/377904000:ℚ) (6411289726798,6424747114832)⟩,⟨powerIntervalFromScaled (49894429015466333/100000000000000000:ℚ) (3588795952712,3594378286050), powerIntervalFromScaled (29009605234827559/40000000000000000:ℚ) (6228155841801,6232630332202)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6426870624559,6440286979054)⟩,⟨powerIntervalFromScaled (21733617637022121/40000000000000000:ℚ) (4069244185861,4074797280773), powerIntervalFromScaled (161155685089787717/200000000000000000:ℚ) (7273912437123,7277424810826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563)⟩,⟨powerIntervalFromScaled (16706268038986121/40000000000000000:ℚ) (2761296444350,2766691306589), powerIntervalFromScaled (135192538505207717/200000000000000000:ℚ) (5614581426140,5619499003056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6411289726798,6424747114832), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8501444255655,8507957132325)⟩,⟨powerIntervalFromScaled (13462937023938121/40000000000000000:ℚ) (2008847817922,2013744038515), powerIntervalFromScaled (125784711902767717/200000000000000000:ℚ) (5048316959070,5053553363724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6426870624559,6440286979054), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491)⟩,⟨powerIntervalFromScaled (208033024836239041/500000000000000000:ℚ) (2745809914547,2751197988605), powerIntervalFromScaled (746228960422509063/1000000000000000000:ℚ) (6495639435901,6499891524100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (150583048209889041/500000000000000000:ℚ) (1705276249110,1709857395408), powerIntervalFromScaled (620157795049609063/1000000000000000000:ℚ) (4944951320345,4950235831638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8501444255655,8507957132325), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781)⟩,⟨powerIntervalFromScaled (89078288421739041/500000000000000000:ℚ) (786559626485,789598855406), powerIntervalFromScaled (538771597312909063/1000000000000000000:ℚ) (4018910536108,4024470915099)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10921128160473,10925689806203)⟩,⟨powerIntervalFromScaled (294542622312857409/1000000000000000000:ℚ) (1650287438874,1654803125619), powerIntervalFromScaled (694045533482607793/1000000000000000000:ℚ) (5837358718398,5842126619072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725)⟩,⟨powerIntervalFromScaled (196946487660657409/1000000000000000000:ℚ) (911834723011,915152849380), powerIntervalFromScaled (578652953130307793/1000000000000000000:ℚ) (4464986519307,4470450338624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13606733590084,13626608744005)⟩,⟨powerIntervalFromScaled (24450728532657409/1000000000000000000:ℚ) (42116188119,42467049533), powerIntervalFromScaled (455937521135807793/1000000000000000000:ℚ) (3142310479357,3147832559627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10921128160473,10925689806203), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639)⟩,⟨powerIntervalFromScaled (44764000957077681/250000000000000000:ℚ) (792419556501,795472472628), powerIntervalFromScaled (650143842206662537/1000000000000000000:ℚ) (5301372750363,5306477969563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725), powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658)⟩,⟨powerIntervalFromScaled (26633306731602681/250000000000000000:ℚ) (368618848505,370468792934), powerIntervalFromScaled (553068492195762537/1000000000000000000:ℚ) (4177083834259,4182618159405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13606733590084,13626608744005), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (381583299245562537/1000000000000000000:ℚ) (2417076948480,2422288395662)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054)⟩,⟨powerIntervalFromScaled (70898680318956577/1000000000000000000:ℚ) (202263210393,203463418070), powerIntervalFromScaled (307754710817160723/500000000000000000:ℚ) (4890417532077,4895726107853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219)⟩,⟨powerIntervalFromScaled (30866245802456577/1000000000000000000:ℚ) (59374417271,59837876591), powerIntervalFromScaled (271721733095610723/500000000000000000:ℚ) (4070381506474,4075934425845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953), powerIntervalFromScaled (5944789937/4282912000:ℚ) (19973695918043,20039293562974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (157745105023660723/500000000000000000:ℚ) (1826158379468,1830874076665)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18288499260249,18340898994721)⟩,⟨powerIntervalFromScaled (14326328655931747/100000000000000000:ℚ) (570425390420,572908596878), powerIntervalFromScaled (446251803554683617/1000000000000000000:ℚ) (3044417064346,3049913512959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454)⟩,⟨powerIntervalFromScaled (12229698858601747/100000000000000000:ℚ) (451763756063,453890925960), powerIntervalFromScaled (406506649792783617/1000000000000000000:ℚ) (2653332405452,2658677158999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (19973695918043,20039293562974), powerIntervalFromScaled (37151953307/25697472000:ℚ) (21766697361934,21847082641666)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20735507813518253/100000000000000000:ℚ) (983745522029,987211662926)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18288499260249,18340898994721), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (213265036987662769/500000000000000000:ℚ) (2848199127198,2853629657330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (202861425207712769/500000000000000000:ℚ) (2645795235443,2651136244954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (21766697361934,21847082641666), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23640951256279,23737548849002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (262577405806864861/1000000000000000000:ℚ) (1393233381379,1397404516522)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3086940199399,3104102846981)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323861129618743423/1000000000000000000:ℚ) (1898022681987,1902812556341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (120138137/321218400:ℚ) (1243101568237,1255387527539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1038068842458,1049220092210), powerIntervalFromScaled (49037531/100380750:ℚ) (2189886962801,2205631301506)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (411081914929843423/1000000000000000000:ℚ) (2697466344751,2702832372396)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3086940199399,3104102846981), powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657)⟩,⟨powerIntervalFromScaled (55000130380337463/1000000000000000000:ℚ) (139116838511,140021801830), powerIntervalFromScaled (559574377126942591/1000000000000000000:ℚ) (4249708645773,4255227944488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1243101568237,1255387527539), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (262510613110837463/1000000000000000000:ℚ) (1392711048643,1396881414451), powerIntervalFromScaled (743958240243142591/1000000000000000000:ℚ) (6466527041574,6470804157684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2189886962801,2205631301506), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (131445960664037463/1000000000000000000:ℚ) (502448912459,504733328389), powerIntervalFromScaled (649279700786742591/1000000000000000000:ℚ) (5290990181922,5296101149845)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490)⟩,⟨powerIntervalFromScaled (323103118572590937/1000000000000000000:ℚ) (1891478505535,1896261798466), powerIntervalFromScaled (265142754450410959/500000000000000000:ℚ) (3925958135818,3931529444557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223)⟩,⟨powerIntervalFromScaled (536232399599290937/1000000000000000000:ℚ) (3991024139459,3996588143270), powerIntervalFromScaled (368871257972660959/500000000000000000:ℚ) (6387052091695,6391396518522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4780473890513,4797145378279)⟩,⟨powerIntervalFromScaled (386749439293690937/1000000000000000000:ℚ) (2465464431191,2470705927957), powerIntervalFromScaled (303388958587560959/500000000000000000:ℚ) (4788508608358,4793859674829)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436)⟩,⟨powerIntervalFromScaled (79294370532552283/200000000000000000:ℚ) (2557358880048,2562653500169), powerIntervalFromScaled (30632397108239339/62500000000000000:ℚ) (3495619656153,3501196745650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657)⟩,⟨powerIntervalFromScaled (122187946468132283/200000000000000000:ℚ) (4836996765628,4842328020882), powerIntervalFromScaled (43963037387458089/62500000000000000:ℚ) (5953800077417,5958484585189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4780473890513,4797145378279), powerIntervalFromScaled (190739977/256974720:ℚ) (5315802141068,5331670408536)⟩,⟨powerIntervalFromScaled (90432085390552283/200000000000000000:ℚ) (3104016996636,3109529609481), powerIntervalFromScaled (34616455328014339/62500000000000000:ℚ) (4185934462519,4191467058221)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6109037916377,6123255521740)⟩,⟨powerIntervalFromScaled (418464559841623191/1000000000000000000:ℚ) (2769172448903,2774570712813), powerIntervalFromScaled (463703911166889277/1000000000000000000:ℚ) (3221521424668,3227060851299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657), powerIntervalFromScaled (331943657/513949440:ℚ) (3958268328573,3975610158599)⟩,⟨powerIntervalFromScaled (633229096155723191/1000000000000000000:ℚ) (5099338913882,5104550385892), powerIntervalFromScaled (678434897173989277/1000000000000000000:ℚ) (5644873777950,5649771777947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5315802141068,5331670408536), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5594743178718,5610090558173)⟩,⟨powerIntervalFromScaled (469781056198323191/1000000000000000000:ℚ) (3283943956940,3289494968003), powerIntervalFromScaled (519503237472989277/1000000000000000000:ℚ) (3808868365935,3814448682073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6109037916377,6123255521740), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715)⟩,⟨powerIntervalFromScaled (413826987760658883/1000000000000000000:ℚ) (2724057998490,2729436314088), powerIntervalFromScaled (18284282781253879/40000000000000000:ℚ) (3154198339328,3159723214263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3958268328573,3975610158599), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (628637992402158883/1000000000000000000:ℚ) (5044938737438,5050176765404), powerIntervalFromScaled (26887361132469879/40000000000000000:ℚ) (5568382205021,5573329161463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5594743178718,5610090558173), powerIntervalFromScaled (1557/2000:ℚ) (5881231407640,5895975655721)⟩,⟨powerIntervalFromScaled (460507933660058883/1000000000000000000:ℚ) (3188848262822,3194380896596), powerIntervalFromScaled (20341461731889879/40000000000000000:ℚ) (3690951677591,3696535546380)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6594190010957,6607154603132)⟩,⟨powerIntervalFromScaled (16258492444924441/40000000000000000:ℚ) (2652905852086,2658250394613), powerIntervalFromScaled (223903945301160369/500000000000000000:ℚ) (3060077162441,3065578028319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084)⟩,⟨powerIntervalFromScaled (24842733093116441/40000000000000000:ℚ) (4955656257661,4960935937743), powerIntervalFromScaled (331489644586410369/500000000000000000:ℚ) (5456357118175,5461372892759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5881231407640,5895975655721), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6175288193555,6189345070736)⟩,⟨powerIntervalFromScaled (17929730574508441/40000000000000000:ℚ) (3064463285860,3069965367113), powerIntervalFromScaled (247300669622460369/500000000000000000:ℚ) (3542848496045,3548428708120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6594190010957,6607154603132), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828)⟩,⟨powerIntervalFromScaled (3963985122371507/10000000000000000:ℚ) (2556661641100,2561955877252), powerIntervalFromScaled (217920294945734951/500000000000000000:ℚ) (2940308652296,2945772597383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469)⟩,⟨powerIntervalFromScaled (6105468530730507/10000000000000000:ℚ) (4832412726895,4837745886745), powerIntervalFromScaled (325426750238834951/500000000000000000:ℚ) (5309904112724,5315004585121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6175288193555,6189345070736), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6476934468786,6490217775449)⟩,⟨powerIntervalFromScaled (4330140852750507/10000000000000000:ℚ) (2912246292159,2917700527098), powerIntervalFromScaled (238865385815834951/500000000000000000:ℚ) (3366180088937,3371743619121)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151)⟩,⟨powerIntervalFromScaled (178886227643515363/500000000000000000:ℚ) (2198093647688,2203150265091), powerIntervalFromScaled (42954892107773667/100000000000000000:ℚ) (2877961436176,2883403250624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469), powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067)⟩,⟨powerIntervalFromScaled (285121321297715363/500000000000000000:ℚ) (4369665266461,4375155638951), powerIntervalFromScaled (64414906277763667/100000000000000000:ℚ) (5229481089733,5234625479112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6476934468786,6490217775449), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7103077158523,7114547056720)⟩,⟨powerIntervalFromScaled (191628719315065363/500000000000000000:ℚ) (2432723606878,2437944930368), powerIntervalFromScaled (46626755148353667/100000000000000000:ℚ) (3247807354113,3253351880528)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (195907827603362769/500000000000000000:ℚ) (2513214459009,2518484196398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (302411099210912769/500000000000000000:ℚ) (4765777384305,4771137482438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7103077158523,7114547056720), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (208691142073962769/500000000000000000:ℚ) (2758622732379,2764016432088)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9615495379670,9617273920652)⟩,⟨powerIntervalFromScaled (414906519837/2500000000000:ℚ) (708511432547,711361829006), powerIntervalFromScaled (74244034497070793/250000000000000000:ℚ) (1670423371154,1674963346102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445)⟩,⟨powerIntervalFromScaled (722778600711/2000000000000:ℚ) (2230924672476,2236006536046), powerIntervalFromScaled (125922172679895793/250000000000000000:ℚ) (3639207712704,3644791347290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9915147932027,9915546482737)⟩,⟨powerIntervalFromScaled (1361353517263/10000000000000:ℚ) (529091268386,531455166875), powerIntervalFromScaled (74244034497070793/250000000000000000:ℚ) (1670423371154,1674963346102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9615495379670,9617273920652), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869)⟩,⟨powerIntervalFromScaled (5503144415096333/100000000000000000:ℚ) (139233596837,140139141361), powerIntervalFromScaled (9066107623867559/40000000000000000:ℚ) (1121617322007,1125345352833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445), powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488)⟩,⟨powerIntervalFromScaled (23605120458906333/100000000000000000:ℚ) (1190838237439,1194687826734), powerIntervalFromScaled (16914704909707559/40000000000000000:ℚ) (2812225472692,2817641733133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9915147932027,9915546482737), powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7867497414439559/40000000000000000:ℚ) (910067473569,913381856557)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36817899034387717/200000000000000000:ℚ) (825470432338,828599326552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886)⟩,⟨powerIntervalFromScaled (5216518113694121/40000000000000000:ℚ) (496639722749,498906526481), powerIntervalFromScaled (73022240910647717/200000000000000000:ℚ) (2264872300846,2269979498125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13208617439281,13226049556151)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5409432671365879/40000000000000000:ℚ) (523946399535,526295111524)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541), powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2665343799284219/25000000000000000:ℚ) (369029599985,370880979338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780)⟩,⟨powerIntervalFromScaled (65505915321789041/500000000000000000:ℚ) (500004906879,502281925636), powerIntervalFromScaled (6702372118121719/25000000000000000:ℚ) (1436597886819,1440831865830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13208617439281,13226049556151), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14109661418921,14132702007508)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72303588214610959/500000000000000000:ℚ) (578329779097,580835271560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (101654785562709063/1000000000000000000:ℚ) (344010974183,345773653392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (101663584943870783/1000000000000000000:ℚ) (344054865988,345817703178), powerIntervalFromScaled (251956685128809063/1000000000000000000:ℚ) (1310973999084,1315020235757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14109661418921,14132702007508), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (22050119013690937/1000000000000000000:ℚ) (36165763525,36475478927), powerIntervalFromScaled (183964493630529217/1000000000000000000:ℚ) (824644402145,827771422314)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16548294892762401/250000000000000000:ℚ) (182791905346,183904804085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353)⟩,⟨powerIntervalFromScaled (122521534997857409/1000000000000000000:ℚ) (452986874550,455117937236), powerIntervalFromScaled (51056566034862401/250000000000000000:ℚ) (961945046587,965367187166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15520004862392,15552369064828)⟩,⟨powerIntervalFromScaled (19910181425012599/250000000000000000:ℚ) (240074596795,241436407347), powerIntervalFromScaled (168125303549642591/1000000000000000000:ℚ) (722161849775,725046177180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67936717292188269/1000000000000000000:ℚ) (189932641835,191077909598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353), powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785)⟩,⟨powerIntervalFromScaled (11420929598436059/100000000000000000:ℚ) (408427020339,410412905162), powerIntervalFromScaled (199424975901188269/1000000000000000000:ℚ) (928798518999,932152314652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15520004862392,15552369064828), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16005845514275,16041566129799)⟩,⟨powerIntervalFromScaled (89384950464911731/1000000000000000000:ℚ) (284598964478,286139492025), powerIntervalFromScaled (18146561271703941/100000000000000000:ℚ) (808187326577,811276746163)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14688103830139,14714890703936)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71597069188350773/1000000000000000000:ℚ) (205206715652,206419866347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080)⟩,⟨powerIntervalFromScaled (107528782656868637/1000000000000000000:ℚ) (373707410433,375575082395), powerIntervalFromScaled (196265942421850773/1000000000000000000:ℚ) (907194414636,910502700783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16005845514275,16041566129799), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16499570491279,16538774090164)⟩,⟨powerIntervalFromScaled (97495325285949227/1000000000000000000:ℚ) (323466412545,325154190285), powerIntervalFromScaled (193183381551531363/1000000000000000000:ℚ) (886271549960,889535016381)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14688103830139,14714890703936), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14876590410066,14904621704535)⟩,⟨powerIntervalFromScaled (10675202964743613/1000000000000000000:ℚ) (12415300917,12541944848), powerIntervalFromScaled (55428111093481241/1000000000000000000:ℚ) (140715354934,141628262489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13737355609957,13758044507888)⟩,⟨powerIntervalFromScaled (125332922629443613/1000000000000000000:ℚ) (468390308288,470569969406), powerIntervalFromScaled (173002344881981241/1000000000000000000:ℚ) (753250083497,756210234462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16499570491279,16538774090164), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16749393513408,16790386492174)⟩,⟨powerIntervalFromScaled (125718555020518759/1000000000000000000:ℚ) (470516050207,472702357021), powerIntervalFromScaled (177901275799156387/1000000000000000000:ℚ) (784898843917,787934181651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14876590410066,14904621704535), powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597)⟩,⟨powerIntervalFromScaled (12715429051624499/1000000000000000000:ℚ) (16066071704,16223611481), powerIntervalFromScaled (58339339900307793/1000000000000000000:ℚ) (151743167846,152710143020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13737355609957,13758044507888), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820)⟩,⟨powerIntervalFromScaled (123636964729324499/1000000000000000000:ℚ) (459078423815,461228799359), powerIntervalFromScaled (172262819911207793/1000000000000000000:ℚ) (748509001102,751457716773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16749393513408,16790386492174), powerIntervalFromScaled (826156537/642436800:ℚ) (17001192290954,17044006799474)⟩,⟨powerIntervalFromScaled (128940970433892207/1000000000000000000:ℚ) (488399559532,490641203274), powerIntervalFromScaled (182121519036075501/1000000000000000000:ℚ) (812496649409,815595963610)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15257358671521,15287938472431)⟩,⟨powerIntervalFromScaled (3810770537277681/250000000000000000:ℚ) (20987941600,21185155373), powerIntervalFromScaled (30868207550066709/500000000000000000:ℚ) (164944668662,165974768352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14193211839664,14216786660913)⟩,⟨powerIntervalFromScaled (30589565825227681/250000000000000000:ℚ) (452097417803,454225650136), powerIntervalFromScaled (85970036374216709/500000000000000000:ℚ) (746442893575,749386611614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17001192290954,17044006799474), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17254968361455,17299636716731)⟩,⟨powerIntervalFromScaled (65874319737433291/500000000000000000:ℚ) (504155157632,506444727059), powerIntervalFromScaled (46481685570222319/250000000000000000:ℚ) (837641876665,840798239662)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15257358671521,15287938472431), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15449642020540,15481526087479)⟩,⟨powerIntervalFromScaled (3651988913961561/200000000000000000:ℚ) (27388329695,27634526519), powerIntervalFromScaled (32810459344550371/500000000000000000:ℚ) (180467436535,181569707530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14193211839664,14216786660913), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644)⟩,⟨powerIntervalFromScaled (24299701790661561/200000000000000000:ℚ) (447423011974,449536325926), powerIntervalFromScaled (86017800937400371/500000000000000000:ℚ) (747054244242,749999441960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17254968361455,17299636716731), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17510723252837,17557277938076)⟩,⟨powerIntervalFromScaled (67070025152149629/500000000000000000:ℚ) (517701072073,520031245916), powerIntervalFromScaled (37863048097978439/200000000000000000:ℚ) (860239737874,863446390179)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15449642020540,15481526087479), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15643192619387,15676401080366)⟩,⟨powerIntervalFromScaled (4353551661278551/200000000000000000:ℚ) (35485235427,35790154105), powerIntervalFromScaled (17498599332492517/250000000000000000:ℚ) (198472300377,199655742594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14656903145406,14683485136115)⟩,⟨powerIntervalFromScaled (24211870546298551/200000000000000000:ℚ) (445041394727,447147079215), powerIntervalFromScaled (43137717784967517/250000000000000000:ℚ) (750354548247,753307720713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17510723252837,17557277938076), powerIntervalFromScaled (33744874669/25697472000:ℚ) (17768458483538,17816932147237)⟩,⟨powerIntervalFromScaled (34028431474932483/250000000000000000:ℚ) (528967390445,531330924172), powerIntervalFromScaled (38457069676141449/200000000000000000:ℚ) (880205747004,883456080013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15643192619387,15676401080366), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958)⟩,⟨powerIntervalFromScaled (3221028359699229/125000000000000000:ℚ) (45503419164,45877116024), powerIntervalFromScaled (1871459098535549/25000000000000000:ℚ) (219131566389,220405089844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14656903145406,14683485136115), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224)⟩,⟨powerIntervalFromScaled (15130300993874229/125000000000000000:ℚ) (444949582286,447054972266), powerIntervalFromScaled (4337182783488049/25000000000000000:ℚ) (756364416784,759332054684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (17768458483538,17816932147237), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18028175562635,18078601017679)⟩,⟨powerIntervalFromScaled (3441705561841951/25000000000000000:ℚ) (537895635157,540285346014), powerIntervalFromScaled (24354429824313271/125000000000000000:ℚ) (897465359254,900752896668)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16034098853407,16070016842412)⟩,⟨powerIntervalFromScaled (30263017049232853/1000000000000000000:ℚ) (57672052589,58124788295), powerIntervalFromScaled (80214299179780353/1000000000000000000:ℚ) (242627401641,243999778408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15128442669780,15158154493844)⟩,⟨powerIntervalFromScaled (121449251906032853/1000000000000000000:ℚ) (447155679357,449268137877), powerIntervalFromScaled (174846321687180353/1000000000000000000:ℚ) (765113617728,768102184862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18028175562635,18078601017679), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18289875989965,18342286212735)⟩,⟨powerIntervalFromScaled (138802127998919647/1000000000000000000:ℚ) (544438451400,546847202095), powerIntervalFromScaled (196963919983067147/1000000000000000000:ℚ) (911953685537,915272063705)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16034098853407,16070016842412), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16231456121303,16268759421227)⟩,⟨powerIntervalFromScaled (35253760441158049/1000000000000000000:ℚ) (72223282980,72765413307), powerIntervalFromScaled (3442546113062259/40000000000000000:ℚ) (269150396456,270630208851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15128442669780,15158154493844), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987)⟩,⟨powerIntervalFromScaled (122281427465158049/1000000000000000000:ℚ) (451679033061,453805933125), powerIntervalFromScaled (7065170847570259/40000000000000000:ℚ) (776641053462,779656963782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18289875989965,18342286212735), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18553561256242,18607989385734)⟩,⟨powerIntervalFromScaled (5580562433169741/40000000000000000:ℚ) (548559395101,550980076412), powerIntervalFromScaled (198669236009541951/1000000000000000000:ℚ) (923615273112,926958220466)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16231456121303,16268759421227), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953)⟩,⟨powerIntervalFromScaled (20609508362712367/1000000000000000000:ℚ) (32737653832,33022999262), powerIntervalFromScaled (119111046123662537/1000000000000000000:ℚ) (434524848350,436596609971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585)⟩,⟨powerIntervalFromScaled (99107823399512367/1000000000000000000:ℚ) (331382606815,333099474020), powerIntervalFromScaled (205540700970262537/1000000000000000000:ℚ) (971084441484,974525118720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18553561256242,18607989385734), powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636)⟩,⟨powerIntervalFromScaled (113099467370237463/1000000000000000000:ℚ) (402590635308,404556973423), powerIntervalFromScaled (226924268205587633/1000000000000000000:ℚ) (1123598753180,1127330351975)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17033598384839,17076648619899)⟩,⟨powerIntervalFromScaled (32826338834456577/1000000000000000000:ℚ) (65014516632,65512983256), powerIntervalFromScaled (134540359683925831/1000000000000000000:ℚ) (519979845524,522316796710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142)⟩,⟨powerIntervalFromScaled (102511767910156577/1000000000000000000:ℚ) (348294089130,350072144643), powerIntervalFromScaled (212489092138425831/1000000000000000000:ℚ) (1019855965354,1023393380928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636), powerIntervalFromScaled (1179165737/856582400:ℚ) (19628180212399,19691014580777)⟩,⟨powerIntervalFromScaled (111150561767774169/1000000000000000000:ℚ) (392407314667,394339238236), powerIntervalFromScaled (228610257253343423/1000000000000000000:ℚ) (1135924860479,1139678536046)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17033598384839,17076648619899), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476)⟩,⟨powerIntervalFromScaled (5881427045694379/125000000000000000:ℚ) (110524927188,111282724320), powerIntervalFromScaled (30394191149502393/200000000000000000:ℚ) (622256450659,624882858062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142), powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270)⟩,⟨powerIntervalFromScaled (13454967535769379/125000000000000000:ℚ) (374275933704,376145579712), powerIntervalFromScaled (44231916578842393/200000000000000000:ℚ) (1081782054447,1085437212554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19628180212399,19691014580777), powerIntervalFromScaled (527069327/377904000:ℚ) (20177436831654,20244677318432)⟩,⟨powerIntervalFromScaled (21497445401697607/200000000000000000:ℚ) (373494559675,375361492231), powerIntervalFromScaled (28572577603755621/125000000000000000:ℚ) (1135707818234,1139461106830)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476), powerIntervalFromScaled (67647347827/51394944000:ℚ) (17856119998847,17905250431254)⟩,⟨powerIntervalFromScaled (63296449876735721/1000000000000000000:ℚ) (171124697979,172183786575), powerIntervalFromScaled (171413053041394499/1000000000000000000:ℚ) (743073059305,746008607509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893)⟩,⟨powerIntervalFromScaled (114502774712835721/1000000000000000000:ℚ) (409974880871,411965928285), powerIntervalFromScaled (231561773651294499/1000000000000000000:ℚ) (1157606928200,1161398945790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20177436831654,20244677318432), powerIntervalFromScaled (18153228181/12848736000:ℚ) (20734673555130,20806457173505)⟩,⟨powerIntervalFromScaled (102099768709805501/1000000000000000000:ℚ) (346232830035,348003495735), powerIntervalFromScaled (226824224348364279/1000000000000000000:ℚ) (1122868702030,1126598986838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (17856119998847,17905250431254), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424)⟩,⟨powerIntervalFromScaled (16314545119885861/200000000000000000:ℚ) (248707860188,250105240377), powerIntervalFromScaled (96438255535410723/500000000000000000:ℚ) (884197273980,887456256391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863)⟩,⟨powerIntervalFromScaled (24622298571105861/200000000000000000:ℚ) (456205474166,458346756635), powerIntervalFromScaled (121852457584110723/500000000000000000:ℚ) (1248184091384,1252129737689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (20734673555130,20806457173505), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21299901724643,21376366732131)⟩,⟨powerIntervalFromScaled (47489422278739277/500000000000000000:ℚ) (311236024419,312878276918), powerIntervalFromScaled (44666069654254139/200000000000000000:ℚ) (1097468771507,1101152887721)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19128223176193,19187110693229)⟩,⟨powerIntervalFromScaled (5864211670851747/100000000000000000:ℚ) (152905369464,153877969979), powerIntervalFromScaled (284308534389783617/1000000000000000000:ℚ) (1566471684385,1570882209812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345)⟩,⟨powerIntervalFromScaled (7998648409691747/100000000000000000:ℚ) (241612425263,242980605904), powerIntervalFromScaled (325535612530183617/1000000000000000000:ℚ) (1912504814576,1917309131867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21299901724643,21376366732131), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22454377128298,22540624601460)⟩,⟨powerIntervalFromScaled (18177760229816383/1000000000000000000:ℚ) (27206832761,27451674921), powerIntervalFromScaled (27670927411458253/100000000000000000:ℚ) (1505150676576,1509479969078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19128223176193,19187110693229), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (171278841190462769/500000000000000000:ℚ) (2061713723576,2066657370937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (181868363566462769/500000000000000000:ℚ) (2252316446998,2257414364986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22454377128298,22540624601460), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23640951256279,23737548849002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (262577405806864861/1000000000000000000:ℚ) (1393233381379,1397404516522)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T16Pack4Fast.wy smallRowParametersB1T16Pack4Fast.wz smallRowParametersB1T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7579941273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5525813273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-233731/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7868252273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4598732273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-7303/50000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8575055273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3229359273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-76913/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8684994273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5323978273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-359367/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB1T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB1T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB1T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB1T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
