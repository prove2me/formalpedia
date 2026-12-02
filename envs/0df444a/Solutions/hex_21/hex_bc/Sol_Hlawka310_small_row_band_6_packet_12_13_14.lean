-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_12_13_14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:28:24.212563+00:00
-- url     : https://prove2.me/submissions/e8adc296-f8e5-47e7-8f89-942d5300f463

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

def smallRowParametersB6T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6245619273129/8000000000000:ℚ),(5461459273129/8000000000000:ℚ),(-11227/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (409375663/1284873600:ℚ) (835752538121,845366605764)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (177275061544955673/200000000000000000:ℚ) (8382364866131,8384522161590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (177275061544955673/200000000000000000:ℚ) (8382364866131,8384522161590)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (835752538121,845366605764), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1174843928330,1186495191245)⟩,⟨powerIntervalFromScaled (756712775316688151/1000000000000000000:ℚ) (6650903302882,6654860108457), powerIntervalFromScaled (107070860735771823/125000000000000000:ℚ) (7973192404190,7975826463852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066)⟩,⟨powerIntervalFromScaled (692798044534588151/1000000000000000000:ℚ) (5845389257132,5849968101394), powerIntervalFromScaled (99982782215246823/125000000000000000:ℚ) (7212981801438,7216419154603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410)⟩,⟨powerIntervalFromScaled (733455628100188151/1000000000000000000:ℚ) (6353995779675,6358199387437), powerIntervalFromScaled (104926409048309323/125000000000000000:ℚ) (7740659141298,7743550612276)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1174843928330,1186495191245), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1367884721347,1380482283355)⟩,⟨powerIntervalFromScaled (800537067204509201/1000000000000000000:ℚ) (7221886083991,7225314681005), powerIntervalFromScaled (850517949426064319/1000000000000000000:ℚ) (7890954525242,7893680765357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794)⟩,⟨powerIntervalFromScaled (733405352860609201/1000000000000000000:ℚ) (6353358612102,6357562728096), powerIntervalFromScaled (786869848842964319/1000000000000000000:ℚ) (7042223505994,7045825654967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410), powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391)⟩,⟨powerIntervalFromScaled (773928409800909201/1000000000000000000:ℚ) (6873427828572,6877186950372), powerIntervalFromScaled (827372695853464319/1000000000000000000:ℚ) (7578790136397,7581854804606)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1367884721347,1380482283355), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1576844465560,1590324258670)⟩,⟨powerIntervalFromScaled (403762486650099379/500000000000000000:ℚ) (7314297339105,7317634121453), powerIntervalFromScaled (171335047960571719/200000000000000000:ℚ) (7974667980336,7977300374702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794), powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257)⟩,⟨powerIntervalFromScaled (368668855670749379/500000000000000000:ℚ) (6403256699988,6407420733954), powerIntervalFromScaled (157956558804211719/200000000000000000:ℚ) (7080395451723,7083961280041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527)⟩,⟨powerIntervalFromScaled (388662304757249379/500000000000000000:ℚ) (6917599082426,6921317704315), powerIntervalFromScaled (166035241463731719/200000000000000000:ℚ) (7616388995733,7619413878928)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1576844465560,1590324258670), powerIntervalFromScaled (90542764111/205579776000:ℚ) (1687350060469,1701243417370)⟩,⟨powerIntervalFromScaled (822016361881782913/1000000000000000000:ℚ) (7507118453644,7510258207000), powerIntervalFromScaled (847620441373850771/1000000000000000000:ℚ) (7851657361125,7854427209401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2401933105124,2417772680442)⟩,⟨powerIntervalFromScaled (750363435574582913/1000000000000000000:ℚ) (6569420521304,6573447019020), powerIntervalFromScaled (777643111632450771/1000000000000000000:ℚ) (6921746137604,6925460935982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2007204454923,2022113253807)⟩,⟨powerIntervalFromScaled (789929378238082913/1000000000000000000:ℚ) (7082318052206,7085882043222), powerIntervalFromScaled (817524966582250771/1000000000000000000:ℚ) (7447186664652,7450388439237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (90542764111/205579776000:ℚ) (1687350060469,1701243417370), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1801901547449,1816188280946)⟩,⟨powerIntervalFromScaled (411213576728012257/500000000000000000:ℚ) (7512607512618,7515741550619), powerIntervalFromScaled (847823691802979593/1000000000000000000:ℚ) (7854411899484,7857178700364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2401933105124,2417772680442), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756)⟩,⟨powerIntervalFromScaled (374675378337512257/500000000000000000:ℚ) (6556453961638,6560491414292), powerIntervalFromScaled (776365387337479593/1000000000000000000:ℚ) (6905114287518,6908844398289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2007204454923,2022113253807), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366)⟩,⟨powerIntervalFromScaled (394196340957012257/500000000000000000:ℚ) (7062170937334,7065754143802), powerIntervalFromScaled (815838252357579593/1000000000000000000:ℚ) (7424718970030,7427943814840)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1801901547449,1816188280946), powerIntervalFromScaled (96107799229/205579776000:ℚ) (1920519801723,1935178395702)⟩,⟨powerIntervalFromScaled (410923897204440517/500000000000000000:ℚ) (7504866397064,7508008493630), powerIntervalFromScaled (847039410037554017/1000000000000000000:ℚ) (7843784657944,7846563208176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2663461892366,2679749505864)⟩,⟨powerIntervalFromScaled (373695341696340517/500000000000000000:ℚ) (6531379804433,6535438335207), powerIntervalFromScaled (774141946390654017/1000000000000000000:ℚ) (6876202464191,6879959054119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2280022667827,2295609273269)⟩,⟨powerIntervalFromScaled (392902353326090517/500000000000000000:ℚ) (7028281936062,7031897275387), powerIntervalFromScaled (813102459938954017/1000000000000000000:ℚ) (7388322859189,7391584865850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (96107799229/205579776000:ℚ) (1920519801723,1935178395702), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2043225188016,2058232824258)⟩,⟨powerIntervalFromScaled (820280529980676577/1000000000000000000:ℚ) (7483938029289,7487101854190), powerIntervalFromScaled (105658762736564613/125000000000000000:ℚ) (7819826758765,7822631719584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2663461892366,2679749505864), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659)⟩,⟨powerIntervalFromScaled (744486002540576577/1000000000000000000:ℚ) (6494277758645,6498367221076), powerIntervalFromScaled (96371986603527113/125000000000000000:ℚ) (6835099986682,6838893915624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2280022667827,2295609273269), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836)⟩,⟨powerIntervalFromScaled (782167443022876577/1000000000000000000:ℚ) (6980740018510,6984400034582), powerIntervalFromScaled (101164976910264613/125000000000000000:ℚ) (7338093094647,7341405958603)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2043225188016,2058232824258), powerIntervalFromScaled (101672834347/205579776000:ℚ) (2170037587303,2185370171021)⟩,⟨powerIntervalFromScaled (408863906497771109/500000000000000000:ℚ) (7449890105190,7453089097173), powerIntervalFromScaled (84251850964683707/100000000000000000:ℚ) (7782614034863,7785459805912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956)⟩,⟨powerIntervalFromScaled (370319844551021109/500000000000000000:ℚ) (6445251116477,6449380977995), powerIntervalFromScaled (76687054525243707/100000000000000000:ℚ) (6781919638112,6785761343331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2571672858341,2587817355642)⟩,⟨powerIntervalFromScaled (388741547266721109/500000000000000000:ℚ) (6919662537482,6923379257355), powerIntervalFromScaled (80449278676893707/100000000000000000:ℚ) (7274152660004,7277529538100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (101672834347/205579776000:ℚ) (2170037587303,2185370171021), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2300976421440,2316608605646)⟩,⟨powerIntervalFromScaled (814192316002072819/1000000000000000000:ℚ) (7402815174077,7406062414743), powerIntervalFromScaled (83878762672566269/100000000000000000:ℚ) (7732247133306,7735147727366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432)⟩,⟨powerIntervalFromScaled (735854919623472819/1000000000000000000:ℚ) (6384426902020,6388606128348), powerIntervalFromScaled (76182945295836269/100000000000000000:ℚ) (6716797833379,6720697214804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2571672858341,2587817355642), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339)⟩,⟨powerIntervalFromScaled (771754089532772819/1000000000000000000:ℚ) (6845195496018,6848980287106), powerIntervalFromScaled (79862409962186269/100000000000000000:ℚ) (7196653035009,7200106403673)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2300976421440,2316608605646), powerIntervalFromScaled (404486717/755808000:ℚ) (2575308920910,2591459371654)⟩,⟨powerIntervalFromScaled (159145519401187291/200000000000000000:ℚ) (7158499884423,7161990463649), powerIntervalFromScaled (841909752420230903/1000000000000000000:ℚ) (7774388751856,7777243508425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432), powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862)⟩,⟨powerIntervalFromScaled (143005311897027291/200000000000000000:ℚ) (6121794344689,6126176924168), powerIntervalFromScaled (763685451966930903/1000000000000000000:ℚ) (6740750856382,6744629129901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859)⟩,⟨powerIntervalFromScaled (149743154497087291/200000000000000000:ℚ) (6548327623302,6552371922540), powerIntervalFromScaled (799545790373230903/1000000000000000000:ℚ) (7208807132006,7212248584878)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2575308920910,2591459371654), powerIntervalFromScaled (57792711071/102789888000:ℚ) (2866369702278,2882922568125)⟩,⟨powerIntervalFromScaled (156587567509228469/200000000000000000:ℚ) (6990801159537,6994451760059), powerIntervalFromScaled (828483972159670461/1000000000000000000:ℚ) (7593686801578,7596735739395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862), powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151)⟩,⟨powerIntervalFromScaled (140011219268708469/200000000000000000:ℚ) (5935196248919,5939713371009), powerIntervalFromScaled (747861724681670461/1000000000000000000:ℚ) (6537402805154,6541456285584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3384340565590,3401279972405)⟩,⟨powerIntervalFromScaled (146220419423628469/200000000000000000:ℚ) (6324189797633,6328417080099), powerIntervalFromScaled (781530222869470461/1000000000000000000:ℚ) (6972421564067,6976089348870)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (57792711071/102789888000:ℚ) (2866369702278,2882922568125), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3174299728791,3191129915517)⟩,⟨powerIntervalFromScaled (766263645567663691/1000000000000000000:ℚ) (6774069067093,6777917773771), powerIntervalFromScaled (10140331454139963/12500000000000000:ℚ) (7363398637629,7366685942290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822)⟩,⟨powerIntervalFromScaled (681387620737163691/1000000000000000000:ℚ) (5705082676488,5709753913432), powerIntervalFromScaled (9104858310237463/12500000000000000:ℚ) (6289880986867,6294135267126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3384340565590,3401279972405), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644)⟩,⟨powerIntervalFromScaled (709351881154963691/1000000000000000000:ℚ) (6050847771699,6055282496227), powerIntervalFromScaled (9492867874999963/12500000000000000:ℚ) (6685863821803,6689790278708)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3174299728791,3191129915517), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3841304182765,3858278242262)⟩,⟨powerIntervalFromScaled (142306434224346097/200000000000000000:ℚ) (6078075462278,6082490317285), powerIntervalFromScaled (199471689510877149/250000000000000000:ℚ) (7186934576899,7190397451956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270)⟩,⟨powerIntervalFromScaled (124647955824186097/200000000000000000:ℚ) (5007121290844,5012174801272), powerIntervalFromScaled (178254839964102149/250000000000000000:ℚ) (6096669810430,6101070993945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959)⟩,⟨powerIntervalFromScaled (128741037550406097/200000000000000000:ℚ) (5249478727215,5254414633909), powerIntervalFromScaled (185247714179702149/250000000000000000:ℚ) (6449722359882,6453848559450)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3841304182765,3858278242262), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5383384509277,5398769385932)⟩,⟨powerIntervalFromScaled (575179803643827943/1000000000000000000:ℚ) (4452476174802,4457733035905), powerIntervalFromScaled (371779790861862769/500000000000000000:ℚ) (6482458484265,6486557735541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (327602537007462769/500000000000000000:ℚ) (5387244922947,5392106658121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (337846119272612769/500000000000000000:ℚ) (5635455058166,5640170285860)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5383384509277,5398769385932), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9324645474644,9327650649497)⟩,⟨powerIntervalFromScaled (1949249350503/10000000000000:ℚ) (914328600280,917523827179), powerIntervalFromScaled (129162290942731531/200000000000000000:ℚ) (5274626790753,5279549547221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517)⟩,⟨powerIntervalFromScaled (1031587477483/10000000000000:ℚ) (360409230204,362160065459), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (195886748063/5000000000000:ℚ) (87430385071,88036771674), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9324645474644,9327650649497), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14424906595147,14449394352156)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (447553158094411849/1000000000000000000:ℚ) (3084598332922,3089893651140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (355600869557511849/1000000000000000000:ℚ) (2203308086112,2208173713320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (498512344160730903/1000000000000000000:ℚ) (3611694962543,3617062913651)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14424906595147,14449394352156), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17423969627241,17468818282594)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (73721415495675673/200000000000000000:ℚ) (2322195087199,2327144898700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86431506392755673/200000000000000000:ℚ) (2930608921992,2935859136031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412)⟩,⟨powerIntervalFromScaled (14157744160954209/100000000000000000:ℚ) (572711303233,575104920265), powerIntervalFromScaled (130573229352035673/200000000000000000:ℚ) (5359133666048,5364010957287)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17423969627241,17468818282594), powerIntervalFromScaled (69242860141/51394944000:ℚ) (19038027019957,19094860277957)⟩,⟨powerIntervalFromScaled (112712684935582113/1000000000000000000:ℚ) (410271464437,412186628581), powerIntervalFromScaled (7502385130571139/20000000000000000:ℚ) (2382459593212,2387448656160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393)⟩,⟨powerIntervalFromScaled (175802649915682113/1000000000000000000:ℚ) (786140457440,789061516170), powerIntervalFromScaled (8611482189443139/20000000000000000:ℚ) (2914913348889,2920158312927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877)⟩,⟨powerIntervalFromScaled (394834894738282113/1000000000000000000:ℚ) (2567857176524,2572953278454), powerIntervalFromScaled (13695619072411139/20000000000000000:ℚ) (5746695522134,5751339875836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (69242860141/51394944000:ℚ) (19038027019957,19094860277957), powerIntervalFromScaled (720253777/513949440:ℚ) (20729112950221,20799187472713)⟩,⟨powerIntervalFromScaled (34064552062072221/200000000000000000:ℚ) (750551353015,753391071017), powerIntervalFromScaled (452111889676737637/1000000000000000000:ℚ) (3130671947599,3135978555300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702)⟩,⟨powerIntervalFromScaled (45070824053492221/200000000000000000:ℚ) (1130488629900,1134088223394), powerIntervalFromScaled (498485841875637637/1000000000000000000:ℚ) (3611414065961,3616782009811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757)⟩,⟨powerIntervalFromScaled (95506193359552221/200000000000000000:ℚ) (3391494691461,3396846970658), powerIntervalFromScaled (788350640881137637/1000000000000000000:ℚ) (7061620006614,7065203737361)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20729112950221,20799187472713), powerIntervalFromScaled (146833272959/102789888000:ℚ) (21603694490850,21680873122499)⟩,⟨powerIntervalFromScaled (70897440677951307/250000000000000000:ℚ) (1582364548009,1586624705560), powerIntervalFromScaled (87269523047519511/200000000000000000:ℚ) (2972271267423,2977534824050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226)⟩,⟨powerIntervalFromScaled (82398036412626307/250000000000000000:ℚ) (1971596278170,1976270425305), powerIntervalFromScaled (95561686742059511/200000000000000000:ℚ) (3394378009427,3399730625698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25073640425145,25180573788754)⟩,⟨powerIntervalFromScaled (154258351694801307/250000000000000000:ℚ) (4934343303601,4939428827836), powerIntervalFromScaled (157263536372619511/200000000000000000:ℚ) (7034995140507,7038604133383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (146833272959/102789888000:ℚ) (21603694490850,21680873122499), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22497714627264,22582326074311)⟩,⟨powerIntervalFromScaled (312553919347201519/1000000000000000000:ℚ) (1824290124628,1828822135259), powerIntervalFromScaled (23527118245366549/50000000000000000:ℚ) (3319128521517,3324471161734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966)⟩,⟨powerIntervalFromScaled (353674963366401519/1000000000000000000:ℚ) (2185872540799,2190725046430), powerIntervalFromScaled (25341997173641549/50000000000000000:ℚ) (3700300211865,3705668875045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25073640425145,25180573788754), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252)⟩,⟨powerIntervalFromScaled (659548512776701519/1000000000000000000:ℚ) (5439571417087,5444403627568), powerIntervalFromScaled (41727008920071549/50000000000000000:ℚ) (7675032737561,7677995027954)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22497714627264,22582326074311), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23411231837030,23503609517120)⟩,⟨powerIntervalFromScaled (170396414063746059/500000000000000000:ℚ) (2070383693923,2075144081758), powerIntervalFromScaled (7875611480398723/15625000000000000:ℚ) (3670423935719,3675792708293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904)⟩,⟨powerIntervalFromScaled (188393218874746059/500000000000000000:ℚ) (2397966263139,2402965063767), powerIntervalFromScaled (8358158765998723/15625000000000000:ℚ) (4004047281032,4009395337128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471)⟩,⟨powerIntervalFromScaled (350814166050746059/500000000000000000:ℚ) (5954707219457,5959210669235), powerIntervalFromScaled (27573813702519321/31250000000000000:ℚ) (8326899133558,8329122794077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23411231837030,23503609517120), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24344303691107,24444785671816)⟩,⟨powerIntervalFromScaled (36829616753513411/100000000000000000:ℚ) (2319330129864,2324278018997), powerIntervalFromScaled (268413103732313263/500000000000000000:ℚ) (4024915094164,4030260470843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904), powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475)⟩,⟨powerIntervalFromScaled (39891513063773411/100000000000000000:ℚ) (2606771517726,2611887557736), powerIntervalFromScaled (281021093515263263/500000000000000000:ℚ) (4304484918510,4309779499683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176)⟩,⟨powerIntervalFromScaled (74326338255753411/100000000000000000:ℚ) (6478681013767,6482783386965), powerIntervalFromScaled (464886221650313263/500000000000000000:ℚ) (8989514556290,8990911181168)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24344303691107,24444785671816), powerIntervalFromScaled (313144168831/205579776000:ℚ) (24818190360255,24922852703375)⟩,⟨powerIntervalFromScaled (53583408366015439/125000000000000000:ℚ) (2896047336877,2901285827214), powerIntervalFromScaled (26029301213303587/50000000000000000:ℚ) (3848035188343,3853398193891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123)⟩,⟨powerIntervalFromScaled (56707909671065439/125000000000000000:ℚ) (3146400542355,3151710776862), powerIntervalFromScaled (27143671602043587/50000000000000000:ℚ) (4091418082494,4096753871681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28785308738853,28926552901302)⟩,⟨powerIntervalFromScaled (102257227538840439/125000000000000000:ℚ) (7454288949199,7457483410478), powerIntervalFromScaled (46047802202938587/50000000000000000:ℚ) (8865083666711,8866641188142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (313144168831/205579776000:ℚ) (24818190360255,24922852703375), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25296986884069,25405915823315)⟩,⟨powerIntervalFromScaled (88488537593951129/200000000000000000:ℚ) (3033206233170,3038487773616), powerIntervalFromScaled (535844979336756849/1000000000000000000:ℚ) (4014156823131,4019503600919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946)⟩,⟨powerIntervalFromScaled (92906754270831129/200000000000000000:ℚ) (3257306542174,3262639126951), powerIntervalFromScaled (555140258899856849/1000000000000000000:ℚ) (4227373797651,4232685108993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28785308738853,28926552901302), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066)⟩,⟨powerIntervalFromScaled (167830905165911129/200000000000000000:ℚ) (7737195679875,7740090908697), powerIntervalFromScaled (943713674611856849/1000000000000000000:ℚ) (9187391321914,9188526927742)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25296986884069,25405915823315), powerIntervalFromScaled (318709203949/205579776000:ℚ) (25780700217146,25893982551007)⟩,⟨powerIntervalFromScaled (456030047596988091/1000000000000000000:ℚ) (3170443809378,3175759366483), powerIntervalFromScaled (550918930162657179/1000000000000000000:ℚ) (4180429346279,4185749840823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451)⟩,⟨powerIntervalFromScaled (475153726921088091/1000000000000000000:ℚ) (3366823237704,3372172486190), powerIntervalFromScaled (567158383707057179/1000000000000000000:ℚ) (4361929029714,4367209836628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29896441627776,30048406261029)⟩,⟨powerIntervalFromScaled (860136381347888091/1000000000000000000:ℚ) (8021847636428,8024426575842), powerIntervalFromScaled (966361301164857179/1000000000000000000:ℚ) (9511733695453,9512428096374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (318709203949/205579776000:ℚ) (25780700217146,25893982551007), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26269337262818,26387060351054)⟩,⟨powerIntervalFromScaled (234714090691742527/500000000000000000:ℚ) (3307637009097,3312977908226), powerIntervalFromScaled (141451648443194357/250000000000000000:ℚ) (4346727860272,4352012420123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748)⟩,⟨powerIntervalFromScaled (242760924427242527/500000000000000000:ℚ) (3474842018916,3480202611900), powerIntervalFromScaled (144731595860544357/250000000000000000:ℚ) (4494969417710,4500214112244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29896441627776,30048406261029), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351)⟩,⟨powerIntervalFromScaled (440501161223242527/500000000000000000:ℚ) (8308133507820,8310379499858), powerIntervalFromScaled (247224437175619357/250000000000000000:ℚ) (9837996427112,9838230759036)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26269337262818,26387060351054), powerIntervalFromScaled (324274239067/205579776000:ℚ) (26762904873974,26885156634157)⟩,⟨powerIntervalFromScaled (48263594607278831/100000000000000000:ℚ) (3444667335942,3450025259471), powerIntervalFromScaled (145126677661422973/250000000000000000:ℚ) (4512931552517,4518170927750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748), powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160)⟩,⟨powerIntervalFromScaled (49563686436128831/100000000000000000:ℚ) (3581258236523,3586625215392), powerIntervalFromScaled (147610714961497973/250000000000000000:ℚ) (4626384307244,4631587693192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31030205738355,31193308176779)⟩,⟨powerIntervalFromScaled (90175130516578831/100000000000000000:ℚ) (8595944879599,8597841663847), powerIntervalFromScaled (252830466226972973/250000000000000000:ℚ) (10165823732759,10166067910059)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (26762904873974,26885156634157), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27261409853859,27388278757972)⟩,⟨powerIntervalFromScaled (495652218859406231/1000000000000000000:ℚ) (3581420546086,3586787531138), powerIntervalFromScaled (119003608781324949/200000000000000000:ℚ) (4678923445921,4684108785291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830)⟩,⟨powerIntervalFromScaled (505497522326606231/1000000000000000000:ℚ) (3685971017715,3691339777437), powerIntervalFromScaled (120341287718484949/200000000000000000:ℚ) (4756066590589,4761223876390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31030205738355,31193308176779), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613)⟩,⟨powerIntervalFromScaled (922382305297506231/1000000000000000000:ℚ) (8885176073691,8886707785722), powerIntervalFromScaled (206726503874144949/200000000000000000:ℚ) (10495098441878,10495839146196)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27261409853859,27388278757972), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27764858956855,27896434027938)⟩,⟨powerIntervalFromScaled (7944935886007473/15625000000000000:ℚ) (3717786374905,3723154810678), powerIntervalFromScaled (304669689281733809/500000000000000000:ℚ) (4844590174965,4849713022777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299)⟩,⟨powerIntervalFromScaled (16096956018949321/31250000000000000:ℚ) (3788883100195,3794249382061), powerIntervalFromScaled (306357884249783809/500000000000000000:ℚ) (4883912561630,4889019353067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645)⟩,⟨powerIntervalFromScaled (14732723714244973/15625000000000000:ℚ) (9175724001965,9176875171666), powerIntervalFromScaled (527914301417083809/500000000000000000:ℚ) (10825948785164,10827203613439)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27764858956855,27896434027938), powerIntervalFromScaled (662461065929/411159552000:ℚ) (28018439652093,28152401361599)⟩,⟨powerIntervalFromScaled (540049471783427841/1000000000000000000:ℚ) (4060319296911,4065659767264), powerIntervalFromScaled (597746687131102483/1000000000000000000:ℚ) (4710347071036,4715521205109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299), powerIntervalFromScaled (649651937/403097600:ℚ) (28035243632258,28169363876629)⟩,⟨powerIntervalFromScaled (543394441451527841/1000000000000000000:ℚ) (4097163884101,4102498770596), powerIntervalFromScaled (599442938634102483/1000000000000000000:ℚ) (4729914976909,4735081978762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32479331141239,32656950530313)⟩,⟨powerIntervalFromScaled (982229931814327841/1000000000000000000:ℚ) (9741103278569,9741475910158), powerIntervalFromScaled (1048201604002502483/1000000000000000000:ℚ) (10711897194311,10712973098753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (662461065929/411159552000:ℚ) (28018439652093,28152401361599), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (273231982604537231/500000000000000000:ℚ) (4131066984156,4136396305674), powerIntervalFromScaled (604613503446256127/1000000000000000000:ℚ) (4789720562860,4794865036980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28035243632258,28169363876629), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (274072181612787231/500000000000000000:ℚ) (4149664505120,4154990601451), powerIntervalFromScaled (604613503446256127/1000000000000000000:ℚ) (4789720562860,4794865036980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32479331141239,32656950530313), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (496276557061837231/500000000000000000:ℚ) (9891242870275,9891400608759), powerIntervalFromScaled (1059053009145756127/1000000000000000000:ℚ) (10874279938570,10875611119912)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (51813019/171316480:ℚ) (746428597318,755408508687)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (746428597318,755408508687), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1342659861977,1355141345864)⟩,⟨powerIntervalFromScaled (77277184745652221/200000000000000000:ℚ) (2487868676612,2492921078933), powerIntervalFromScaled (12927407380021139/20000000000000000:ℚ) (5281306407078,5286225641287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460), powerIntervalFromScaled (649651937/2141456000:ℚ) (751412358047,760428906559)⟩,⟨powerIntervalFromScaled (89171433531752221/200000000000000000:ℚ) (3067512768214,3072803645571), powerIntervalFromScaled (13796830842611139/20000000000000000:ℚ) (5808931596623,5813534925248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432), powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117)⟩,⟨powerIntervalFromScaled (74006536300592221/200000000000000000:ℚ) (2335345992261,2340304561853), powerIntervalFromScaled (12769837117001139/20000000000000000:ℚ) (5187397294541,5192364910778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1342659861977,1355141345864), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648)⟩,⟨powerIntervalFromScaled (50454288852364209/100000000000000000:ℚ) (3675791831354,3681160610325), powerIntervalFromScaled (148567852604255673/200000000000000000:ℚ) (6473273369747,6477380206549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (751412358047,760428906559), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (57754198405414209/100000000000000000:ℚ) (4479252855450,4484502118458), powerIntervalFromScaled (160392802682855673/200000000000000000:ℚ) (7240726445113,7244136462492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (47656955343904209/100000000000000000:ℚ) (3381510093876,3386861178176), powerIntervalFromScaled (145311450892435673/200000000000000000:ℚ) (6266757927692,6271030249876)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2598179999104,2614367355464)⟩,⟨powerIntervalFromScaled (613925558894788151/1000000000000000000:ℚ) (4898026579632,4903127495190), powerIntervalFromScaled (90888893798334323/125000000000000000:ℚ) (6273748475339,6278015356191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066)⟩,⟨powerIntervalFromScaled (692798044534588151/1000000000000000000:ℚ) (5845389257132,5849968101394), powerIntervalFromScaled (99982782215246823/125000000000000000:ℚ) (7212981801438,7216419154603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083)⟩,⟨powerIntervalFromScaled (578901120832888151/1000000000000000000:ℚ) (4494682464856,4499927243520), powerIntervalFromScaled (87399972001484323/125000000000000000:ℚ) (5924578099975,5929102623478)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2598179999104,2614367355464), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2850977536893,2867512665484)⟩,⟨powerIntervalFromScaled (651834028991609201/1000000000000000000:ℚ) (5346743588579,5351627668003), powerIntervalFromScaled (708184342348664319/1000000000000000000:ℚ) (6036283337719,6040728617458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794)⟩,⟨powerIntervalFromScaled (733405352860609201/1000000000000000000:ℚ) (6353358612102,6357562728096), powerIntervalFromScaled (786869848842964319/1000000000000000000:ℚ) (7042223505994,7045825654967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359)⟩,⟨powerIntervalFromScaled (612967591404109201/1000000000000000000:ℚ) (4886849390872,4891954964556), powerIntervalFromScaled (673205226521164319/1000000000000000000:ℚ) (5605135640826,5609869633397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2850977536893,2867512665484), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3116473946268,3133262987147)⟩,⟨powerIntervalFromScaled (326615550226249379/500000000000000000:ℚ) (5363516930979,5368391810744), powerIntervalFromScaled (141673191649651719/200000000000000000:ℚ) (6038548171185,6042991812902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794), powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257)⟩,⟨powerIntervalFromScaled (368668855670749379/500000000000000000:ℚ) (6403256699988,6407420733954), powerIntervalFromScaled (157956558804211719/200000000000000000:ℚ) (7080395451723,7083961280041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543)⟩,⟨powerIntervalFromScaled (305154768156449379/500000000000000000:ℚ) (4855878603102,4860996888994), powerIntervalFromScaled (133906614484331719/200000000000000000:ℚ) (5560462794661,5565223999618)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3116473946268,3133262987147), powerIntervalFromScaled (4901722849/8223191040:ℚ) (3254012129222,3270891089435)⟩,⟨powerIntervalFromScaled (665051594675282913/1000000000000000000:ℚ) (5506097812458,5510891427709), powerIntervalFromScaled (693657493303050771/1000000000000000000:ℚ) (5856000952571,5860572607836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2401933105124,2417772680442)⟩,⟨powerIntervalFromScaled (750363435574582913/1000000000000000000:ℚ) (6569420521304,6573447019020), powerIntervalFromScaled (777643111632450771/1000000000000000000:ℚ) (6921746137604,6925460935982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3704195019464,3721186437614)⟩,⟨powerIntervalFromScaled (620022059857382913/1000000000000000000:ℚ) (4969347149085,4974417469615), powerIntervalFromScaled (650755249603050771/1000000000000000000:ℚ) (5333803065235,5338694189740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (4901722849/8223191040:ℚ) (3254012129222,3270891089435), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3394758138752,3411701366553)⟩,⟨powerIntervalFromScaled (331437922447662257/500000000000000000:ℚ) (5479764732828,5484573766067), powerIntervalFromScaled (691157484927679593/1000000000000000000:ℚ) (5825150030960,5829742508604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2401933105124,2417772680442), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756)⟩,⟨powerIntervalFromScaled (374675378337512257/500000000000000000:ℚ) (6556453961638,6560491414292), powerIntervalFromScaled (776365387337479593/1000000000000000000:ℚ) (6905114287518,6908844398289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3704195019464,3721186437614), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812)⟩,⟨powerIntervalFromScaled (307842241534712257/500000000000000000:ℚ) (4918570042711,4923662299815), powerIntervalFromScaled (646139195903479593/1000000000000000000:ℚ) (5278543319879,5283464012599)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3394758138752,3411701366553), powerIntervalFromScaled (42457489033/68526592000:ℚ) (3538722634267,3555703769695)⟩,⟨powerIntervalFromScaled (329897628504790517/500000000000000000:ℚ) (5442548808185,5447379316577), powerIntervalFromScaled (687753750907254017/1000000000000000000:ℚ) (5783229840974,5787850230194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2663461892366,2679749505864)⟩,⟨powerIntervalFromScaled (373695341696340517/500000000000000000:ℚ) (6531379804433,6535438335207), powerIntervalFromScaled (774141946390654017/1000000000000000000:ℚ) (6876202464191,6879959054119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4032863848025,4049776064569)⟩,⟨powerIntervalFromScaled (305194013761090517/500000000000000000:ℚ) (4856792263803,4861910178789), powerIntervalFromScaled (640564902057154017/1000000000000000000:ℚ) (5212055561727,5217010712104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (42457489033/68526592000:ℚ) (3538722634267,3555703769695), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3685916105541,3702908089800)⟩,⟨powerIntervalFromScaled (655813003426476577/1000000000000000000:ℚ) (5394559162952,5399416815513), powerIntervalFromScaled (85431227329764613/125000000000000000:ℚ) (5730360248625,5735015207976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2663461892366,2679749505864), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659)⟩,⟨powerIntervalFromScaled (744486002540576577/1000000000000000000:ℚ) (6494277758645,6498367221076), powerIntervalFromScaled (96371986603527113/125000000000000000:ℚ) (6835099986682,6838893915624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4032863848025,4049776064569), powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832)⟩,⟨powerIntervalFromScaled (604135684523276577/1000000000000000000:ℚ) (4784183881326,4789330486952), powerIntervalFromScaled (79254462157789613/125000000000000000:ℚ) (5134518073999,5139511845959)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3685916105541,3702908089800), powerIntervalFromScaled (132201862973/205579776000:ℚ) (3836348878551,3853323963092)⟩,⟨powerIntervalFromScaled (325466216894221109/500000000000000000:ℚ) (5335927801126,5340817772018), powerIntervalFromScaled (67824941789433707/100000000000000000:ℚ) (5666683809535,5671379461033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956)⟩,⟨powerIntervalFromScaled (370319844551021109/500000000000000000:ℚ) (6445251116477,6449380977995), powerIntervalFromScaled (76687054525243707/100000000000000000:ℚ) (6781919638112,6785761343331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4376644681821,4393342043804)⟩,⟨powerIntervalFromScaled (298465312858621109/500000000000000000:ℚ) (4700942161943,4706119681835), powerIntervalFromScaled (62655511651873707/100000000000000000:ℚ) (5046135962093,5051171674317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (132201862973/205579776000:ℚ) (3836348878551,3853323963092), powerIntervalFromScaled (263954041/403097600:ℚ) (3990031121014,4006960876343)⟩,⟨powerIntervalFromScaled (645157088932372819/1000000000000000000:ℚ) (5266809828560,5271736691369), powerIntervalFromScaled (67215649760086269/100000000000000000:ℚ) (5592366004090,5597107828409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432)⟩,⟨powerIntervalFromScaled (735854919623472819/1000000000000000000:ℚ) (6384426902020,6388606128348), powerIntervalFromScaled (76182945295836269/100000000000000000:ℚ) (6716797833379,6720697214804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4376644681821,4393342043804), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344)⟩,⟨powerIntervalFromScaled (588776216932272819/1000000000000000000:ℚ) (4607292118591,4612501847524), powerIntervalFromScaled (61812691727386269/100000000000000000:ℚ) (4947141684755,4952221691935)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (3990031121014,4006960876343), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4307183925109,4323935052196)⟩,⟨powerIntervalFromScaled (124496005790347291/200000000000000000:ℚ) (4998194106790,5003251627561), powerIntervalFromScaled (673004282462830903/1000000000000000000:ℚ) (5602688172172,5607423669087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432), powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862)⟩,⟨powerIntervalFromScaled (143005311897027291/200000000000000000:ℚ) (6121794344689,6126176924168), powerIntervalFromScaled (763685451966930903/1000000000000000000:ℚ) (6740750856382,6744629129901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (112235323816807291/200000000000000000:ℚ) (4294790274195,4300087070175), powerIntervalFromScaled (616584135932330903/1000000000000000000:ℚ) (4929088106129,4934175881739)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4307183925109,4323935052196), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4980914155493,4996937828345)⟩,⟨powerIntervalFromScaled (114307262304828469/200000000000000000:ℚ) (4411274854569,4416542947829), powerIntervalFromScaled (8339313675601213/12500000000000000:ℚ) (5531473096702,5536251681084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822)⟩,⟨powerIntervalFromScaled (133448215595288469/200000000000000000:ℚ) (5532637401864,5537415292501), powerIntervalFromScaled (9496379337374963/12500000000000000:ℚ) (6689482238878,6693405539458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5700261635004,5715045581078)⟩,⟨powerIntervalFromScaled (99945107250168469/200000000000000000:ℚ) (3624560932353,3629929181772), powerIntervalFromScaled (7572215192011213/12500000000000000:ℚ) (4803213438930,4808352679524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4980914155493,4996937828345), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5707707882367,5722476714841)⟩,⟨powerIntervalFromScaled (105022464772766097/200000000000000000:ℚ) (3897080218610,3902439501271), powerIntervalFromScaled (154306328843327149/250000000000000000:ℚ) (4936588631143,4941673190972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270)⟩,⟨powerIntervalFromScaled (124647955824186097/200000000000000000:ℚ) (5007121290844,5012174801272), powerIntervalFromScaled (178254839964102149/250000000000000000:ℚ) (6096669810430,6101070993945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5700261635004,5715045581078), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6541767604576,6554573579747)⟩,⟨powerIntervalFromScaled (88380527474646097/200000000000000000:ℚ) (3027791339342,3033071354508), powerIntervalFromScaled (136322641855552149/250000000000000000:ℚ) (4118096287539,4123427786211)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5707707882367,5722476714841), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (381730885946527943/1000000000000000000:ℚ) (2444141925440,2449168859917), powerIntervalFromScaled (278459605881762769/500000000000000000:ℚ) (4247206758253,4252513961017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (327602537007462769/500000000000000000:ℚ) (5387244922947,5392106658121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6541767604576,6554573579747), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (236756619771312769/500000000000000000:ℚ) (3349831219711,3355178227625)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (796751069/755808000:ℚ) (11206967899504,11212881686151)⟩,⟨powerIntervalFromScaled (64018313849/10000000000000:ℚ) (6175958062,6242873319), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517)⟩,⟨powerIntervalFromScaled (1031587477483/10000000000000:ℚ) (360409230204,362160065459), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11206967899504,11212881686151), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15972804586672,16007472264375)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (417374621001730903/1000000000000000000:ℚ) (2785118305510,2790315065921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (355600869557511849/1000000000000000000:ℚ) (2203308086112,2208173713320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (667297345975330903/1000000000000000000:ℚ) (5533319980533,5538097464293)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15972804586672,16007472264375), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17306519264596,17350522305780)⟩,⟨powerIntervalFromScaled (72081427913378563/500000000000000000:ℚ) (588076255034,590511289673), powerIntervalFromScaled (71355495959395673/200000000000000000:ℚ) (2213981680180,2218855240614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (649651937/513949440:ℚ) (16588317358754,16627231323105)⟩,⟨powerIntervalFromScaled (32854506038678563/500000000000000000:ℚ) (186306958319,187392254896), powerIntervalFromScaled (56889676305895673/200000000000000000:ℚ) (1589378355371,1593647117422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242)⟩,⟨powerIntervalFromScaled (196155064909928563/500000000000000000:ℚ) (2543870749785,2548954134245), powerIntervalFromScaled (125742223768635673/200000000000000000:ℚ) (5071559021058,5076582898646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17306519264596,17350522305780), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18697835638476,18752087942310)⟩,⟨powerIntervalFromScaled (19436926074804209/100000000000000000:ℚ) (910517926912,913705401959), powerIntervalFromScaled (423958208910059183/1000000000000000000:ℚ) (2849623103085,2854844897499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16588317358754,16627231323105), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448)⟩,⟨powerIntervalFromScaled (12254907016384209/100000000000000000:ℚ) (463693839635,465775230320), powerIntervalFromScaled (359181697423859183/1000000000000000000:ℚ) (2235842165819,2240731740204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242), powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719)⟩,⟨powerIntervalFromScaled (46427051801284209/100000000000000000:ℚ) (3254606369227,3259938476044), powerIntervalFromScaled (718905785150959183/1000000000000000000:ℚ) (6170443967588,6174790096710)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18697835638476,18752087942310), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19415198262004,19474926161638)⟩,⟨powerIntervalFromScaled (144044900316084777/500000000000000000:ℚ) (1619232866481,1623537750705), powerIntervalFromScaled (8262516897933139/20000000000000000:ℚ) (2743738511945,2748918068596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18813214381892,18868338828294)⟩,⟨powerIntervalFromScaled (111896582244384777/500000000000000000:ℚ) (1119051241903,1122631065251), powerIntervalFromScaled (7049342231245139/20000000000000000:ℚ) (2174960051612,2179804241595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231)⟩,⟨powerIntervalFromScaled (290363936673934777/500000000000000000:ℚ) (4515447114469,4520685736414), powerIntervalFromScaled (14399170525119139/20000000000000000:ℚ) (6183667469958,6188003594675)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19415198262004,19474926161638), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20147084642188,20212526433161)⟩,⟨powerIntervalFromScaled (311835548411882113/1000000000000000000:ℚ) (1818159286837,1822685014760), powerIntervalFromScaled (220733591623623427/500000000000000000:ℚ) (3023427427211,3028706202860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18813214381892,18868338828294), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393)⟩,⟨powerIntervalFromScaled (251637160400682113/1000000000000000000:ℚ) (1328482049068,1332398451868), powerIntervalFromScaled (192577710335223427/500000000000000000:ℚ) (2476286192122,2481331958437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345)⟩,⟨powerIntervalFromScaled (616212438051482113/1000000000000000000:ℚ) (4924741632623,4929831264131), powerIntervalFromScaled (380219052282823427/500000000000000000:ℚ) (6698859171723,6702774279590)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20147084642188,20212526433161), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20518486721353,20586875817272)⟩,⟨powerIntervalFromScaled (9001389871433347/25000000000000000:ℚ) (2243804953914,2248700283793), powerIntervalFromScaled (430880724132637637/1000000000000000000:ℚ) (2917950564048,2923196553602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19982212401765,20046356034152)⟩,⟨powerIntervalFromScaled (7604529814783347/25000000000000000:ℚ) (1753241667000,1757698997212), powerIntervalFromScaled (376828745820637637/1000000000000000000:ℚ) (2398360190052,2403359236143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384)⟩,⟨powerIntervalFromScaled (16910480082135847/25000000000000000:ℚ) (5644327330500,5649037022069), powerIntervalFromScaled (756015931543837637/1000000000000000000:ℚ) (6641945000453,6645909539546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20518486721353,20586875817272), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20893534644810,20964931812910)⟩,⟨powerIntervalFromScaled (185787593041912461/500000000000000000:ℚ) (2349601723523,2354569664936), powerIntervalFromScaled (110923279694308163/250000000000000000:ℚ) (3045755599549,3051040620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19982212401765,20046356034152), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354)⟩,⟨powerIntervalFromScaled (158973877062512461/500000000000000000:ℚ) (1870531001878,1875109436926), powerIntervalFromScaled (97989660505408163/250000000000000000:ℚ) (2540537107392,2545618698325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527)⟩,⟨powerIntervalFromScaled (347012669421462461/500000000000000000:ℚ) (5860544637261,5865113205791), powerIntervalFromScaled (193764045809733163/250000000000000000:ℚ) (6888085811530,6891831539382)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20893534644810,20964931812910), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21272233307665,21346699708035)⟩,⟨powerIntervalFromScaled (382805039502363117/1000000000000000000:ℚ) (2454210117068,2459243016001), powerIntervalFromScaled (3649746686930621/8000000000000000:ℚ) (3172359055974,3177675025606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20782604343082,20853108496911)⟩,⟨powerIntervalFromScaled (331481400577663117/1000000000000000000:ℚ) (1988151702409,1992840796656), powerIntervalFromScaled (3254873718031421/8000000000000000:ℚ) (2683065445167,2688218126640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735)⟩,⟨powerIntervalFromScaled (711403976827863117/1000000000000000000:ℚ) (6076473488292,6080889517275), powerIntervalFromScaled (6350983381090621/8000000000000000:ℚ) (7134103575410,7137617793042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21272233307665,21346699708035), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21654587570808,21732184754083)⟩,⟨powerIntervalFromScaled (78748677816232221/200000000000000000:ℚ) (2557478630436,2562569270023), powerIntervalFromScaled (468454435843621829/1000000000000000000:ℚ) (3297604285775,3302943617233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20782604343082,20853108496911), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702)⟩,⟨powerIntervalFromScaled (68956098524572221/200000000000000000:ℚ) (2105921010175,2110710721582), powerIntervalFromScaled (421528659905521829/1000000000000000000:ℚ) (2825764429991,2830977215805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680)⟩,⟨powerIntervalFromScaled (145710687622612221/200000000000000000:ℚ) (6291962706054,6296215355953), powerIntervalFromScaled (812464303803321829/1000000000000000000:ℚ) (7379841177851,7383111807160)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21654587570808,21732184754083), powerIntervalFromScaled (296401322689/205579776000:ℚ) (22040602261428,22121392166514)⟩,⟨powerIntervalFromScaled (404388505329796977/1000000000000000000:ℚ) (2659262509226,2664404102938), powerIntervalFromScaled (96079903927819511/200000000000000000:ℚ) (3421340862041,3426696457928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21599901634318,21677049095389)⟩,⟨powerIntervalFromScaled (357843426209796977/1000000000000000000:ℚ) (2223665470713,2228546163710), powerIntervalFromScaled (87193042505319511/200000000000000000:ℚ) (2968461293484,2973723665519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404)⟩,⟨powerIntervalFromScaled (745472079481596977/1000000000000000000:ℚ) (6506865608654,6510944611232), powerIntervalFromScaled (166165704125619511/200000000000000000:ℚ) (7625145835035,7628161413361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (22040602261428,22121392166514), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22430282173523,22514327125353)⟩,⟨powerIntervalFromScaled (103684673458126307/250000000000000000:ℚ) (2759423326983,2764609511050), powerIntervalFromScaled (246025863510717951/500000000000000000:ℚ) (3543424221715,3548789465761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21599901634318,21677049095389), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226)⟩,⟨powerIntervalFromScaled (92667157780376307/250000000000000000:ℚ) (2341220072580,2346182519174), powerIntervalFromScaled (225083572604367951/500000000000000000:ℚ) (3110990613712,3116292520733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959)⟩,⟨powerIntervalFromScaled (190539573042676307/250000000000000000:ℚ) (6721039776461,6724935428853), powerIntervalFromScaled (424481902591017951/500000000000000000:ℚ) (7869868879086,7872618553531)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22430282173523,22514327125353), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22626498076794,22712194043874)⟩,⟨powerIntervalFromScaled (439332510630636767/1000000000000000000:ℚ) (3002063606216,3007336180886), powerIntervalFromScaled (24176458093181549/50000000000000000:ℚ) (3453997801154,3459356591134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22223997865386,22306315725610)⟩,⟨powerIntervalFromScaled (397794786382536767/1000000000000000000:ℚ) (2596068044981,2601178686025), powerIntervalFromScaled (22147066501861549/50000000000000000:ℚ) (3038208656334,3043491593344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551)⟩,⟨powerIntervalFromScaled (793150717263336767/1000000000000000000:ℚ) (7124610848493,7128134231122), powerIntervalFromScaled (42185339316566549/50000000000000000:ℚ) (7798677479401,7801505665809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22626498076794,22712194043874), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22823632068395,22910994775715)⟩,⟨powerIntervalFromScaled (8888277683875443/20000000000000000:ℚ) (3052996671474,3058283666782), powerIntervalFromScaled (244501699337462449/500000000000000000:ℚ) (3511355361793,3516718674293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22223997865386,22306315725610), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22434152648992,22518230090834)⟩,⟨powerIntervalFromScaled (8083277261059443/20000000000000000:ℚ) (2657101625609,2662242197400), powerIntervalFromScaled (224863465093412449/500000000000000000:ℚ) (3106540974916,3111841794055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036)⟩,⟨powerIntervalFromScaled (16029097808503443/20000000000000000:ℚ) (7234002572683,7237419229090), powerIntervalFromScaled (426231294903512449/500000000000000000:ℚ) (7917363308356,7920060082327)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22823632068395,22910994775715), powerIntervalFromScaled (604876135063/411159552000:ℚ) (23021684738459,23110729958647)⟩,⟨powerIntervalFromScaled (44942076228360759/100000000000000000:ℚ) (3103447456332,3108747513667), powerIntervalFromScaled (247201614818743731/500000000000000000:ℚ) (3568225321926,3573591769317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22434152648992,22518230090834), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22645370022408,22731225203161)⟩,⟨powerIntervalFromScaled (41047282034330759/100000000000000000:ℚ) (2717999721410,2723168118650), powerIntervalFromScaled (228226377044443731/500000000000000000:ℚ) (3174744042601,3180060523578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766)⟩,⟨powerIntervalFromScaled (80970024575910759/100000000000000000:ℚ) (7343139927553,7346447704203), powerIntervalFromScaled (430580009574693731/500000000000000000:ℚ) (8035817955886,8038380989138)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (23021684738459,23110729958647), powerIntervalFromScaled (607290833/411159552:ℚ) (23220656675135,23311400228320)⟩,⟨powerIntervalFromScaled (454352944108101519/1000000000000000000:ℚ) (3153400666730,3158712478459), powerIntervalFromScaled (499728436945146313/1000000000000000000:ℚ) (3624591711724,3629959961777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22645370022408,22731225203161), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966)⟩,⟨powerIntervalFromScaled (416721472503001519/1000000000000000000:ℚ) (2778744402056,2783938571275), powerIntervalFromScaled (463118600109746313/1000000000000000000:ℚ) (3242799558272,3248129536738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579)⟩,⟨powerIntervalFromScaled (817886592935801519/1000000000000000000:ℚ) (7452006465371,7455203278026), powerIntervalFromScaled (869798867871046313/1000000000000000000:ℚ) (8154024345968,8156451383166)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23220656675135,23311400228320), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23420548464606,23513006218283)⟩,⟨powerIntervalFromScaled (459210230787396973/1000000000000000000:ℚ) (3202841324438,3208163633304), powerIntervalFromScaled (15780587651931821/31250000000000000:ℚ) (3680438868375,3685807643651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23070995487389,23160460855768)⟩,⟨powerIntervalFromScaled (422909635622296973/1000000000000000000:ℚ) (2839318110792,2844536050124), powerIntervalFromScaled (7339441697036223/15625000000000000:ℚ) (3310689575258,3316030942554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825)⟩,⟨powerIntervalFromScaled (826013743501496973/1000000000000000000:ℚ) (7560585959118,7563669792421), powerIntervalFromScaled (27449341609875571/31250000000000000:ℚ) (8271965620607,8274254478962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23420548464606,23513006218283), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23621360691097,23715548559997)⟩,⟨powerIntervalFromScaled (463992425317843977/1000000000000000000:ℚ) (3251754759755,3257086358258), powerIntervalFromScaled (255077059841444557/500000000000000000:ℚ) (3735751429262,3741119506497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23070995487389,23160460855768), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247)⟩,⟨powerIntervalFromScaled (429037127596143977/1000000000000000000:ℚ) (2899703651280,2904943410218), powerIntervalFromScaled (238134780953944557/500000000000000000:ℚ) (3378396489515,3383747192408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380)⟩,⟨powerIntervalFromScaled (834081510842243977/1000000000000000000:ℚ) (7668862397770,7671831304826), powerIntervalFromScaled (443450003810594557/500000000000000000:ℚ) (8389625135293,8391773704156)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23621360691097,23715548559997), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23823093936895,23919027882850)⟩,⟨powerIntervalFromScaled (117174833134262943/250000000000000000:ℚ) (3300126604611,3305466334380), powerIntervalFromScaled (100635580018949/195312500000000:ℚ) (3790514325497,3795880534972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23500880131106,23594029028268)⟩,⟨powerIntervalFromScaled (108775942022762943/250000000000000000:ℚ) (2959884175277,2965143854406), powerIntervalFromScaled (1508607138246309/3125000000000000:ℚ) (3445903028514,3451261068908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666)⟩,⟨powerIntervalFromScaled (210522427537412943/250000000000000000:ℚ) (7776819981803,7779672083750), powerIntervalFromScaled (699501480998921/781250000000000:ℚ) (8506986454653,8508992695107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23823093936895,23919027882850), powerIntervalFromScaled (51412468729/34263296000:ℚ) (24025748782360,24123444814174)⟩,⟨powerIntervalFromScaled (236665379545296059/500000000000000000:ℚ) (3347942786054,3353289537208), powerIntervalFromScaled (260139372575032131/500000000000000000:ℚ) (3844712775807,3850076000714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23500880131106,23594029028268), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904)⟩,⟨powerIntervalFromScaled (220554689255846059/500000000000000000:ℚ) (3019843171057,3025120921770), powerIntervalFromScaled (244589120861532131/500000000000000000:ℚ) (3513192240788,3518555675421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669)⟩,⟨powerIntervalFromScaled (425019079193796059/500000000000000000:ℚ) (7884443118874,7887176604456), powerIntervalFromScaled (451882198549782131/500000000000000000:ℚ) (8624033348285,8625895292728)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (24025748782360,24123444814174), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24229325805938,24328799979258)⟩,⟨powerIntervalFromScaled (477886513398704749/1000000000000000000:ℚ) (3395189520078,3400542230574), powerIntervalFromScaled (262613819104413263/500000000000000000:ℚ) (3898332280734,3903691456523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23935029782154,24031936020455)⟩,⟨powerIntervalFromScaled (447053781968304749/1000000000000000000:ℚ) (3079564452530,3084858476726), powerIntervalFromScaled (247770621164263263/500000000000000000:ℚ) (3580247486071,3585614426199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953)⟩,⟨powerIntervalFromScaled (857926674259204749/1000000000000000000:ℚ) (7991716419678,7994329544808), powerIntervalFromScaled (456053657589163263/500000000000000000:ℚ) (8740749786749,8742465538473)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24229325805938,24328799979258), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24433825584179,24535094001361)⟩,⟨powerIntervalFromScaled (24118320281205249/50000000000000000:ℚ) (3441853305785,3447210960765), powerIntervalFromScaled (53010064292649097/100000000000000000:ℚ) (3951358617134,3956712730861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23935029782154,24031936020455), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470)⟩,⟨powerIntervalFromScaled (22646840162285249/50000000000000000:ℚ) (3139032149014,3144340698781), powerIntervalFromScaled (50184309583739097/100000000000000000:ℚ) (3647052426008,3652421037075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684)⟩,⟨powerIntervalFromScaled (43287753908760249/50000000000000000:ℚ) (8098624693980,8101115781303), powerIntervalFromScaled (92039045505879097/100000000000000000:ℚ) (8857119937736,8858687670510)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24433825584179,24535094001361), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24639248691747,24742327501731)⟩,⟨powerIntervalFromScaled (121692561910354751/250000000000000000:ℚ) (3487920919868,3493282550985), powerIntervalFromScaled (267448777604333191/500000000000000000:ℚ) (4003777832965,4009125922623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24373450227612,24474188087772)⟩,⟨powerIntervalFromScaled (114689567193229751/250000000000000000:ℚ) (3198230695601,3203552072881), powerIntervalFromScaled (254041806906383191/500000000000000000:ℚ) (3713591015381,3718959516671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640)⟩,⟨powerIntervalFromScaled (218380798055754751/250000000000000000:ℚ) (8205152946803,8207520385256), powerIntervalFromScaled (464306811849783191/500000000000000000:ℚ) (8973128162370,8974546120006)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24639248691747,24742327501731), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24845595701433,24950501099617)⟩,⟨powerIntervalFromScaled (49109785300683411/100000000000000000:ℚ) (3533379411378,3538744096121), powerIntervalFromScaled (539618172781092647/1000000000000000000:ℚ) (4055576242349,4060917396195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24373450227612,24474188087772), powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475)⟩,⟨powerIntervalFromScaled (46451800659333411/100000000000000000:ℚ) (3257144824069,3262477380311), powerIntervalFromScaled (514262609566892647/1000000000000000000:ℚ) (3779847493827,3785214158112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233)⟩,⟨powerIntervalFromScaled (88123084013713411/100000000000000000:ℚ) (8311286374782,8313528619148), powerIntervalFromScaled (936776629842692647/1000000000000000000:ℚ) (9088759011681,9090025507607)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24845595701433,24950501099617), powerIntervalFromScaled (629023114433/411159552000:ℚ) (25052867184171,25159615412279)⟩,⟨powerIntervalFromScaled (19813961477103913/40000000000000000:ℚ) (3578216096753,3583582957763), powerIntervalFromScaled (27213114757823587/50000000000000000:ℚ) (4106740420860,4112073776735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24816147213676,24920791442006)⟩,⟨powerIntervalFromScaled (18808633853415913/40000000000000000:ℚ) (3315759554312,3321101690115), powerIntervalFromScaled (26018994906458587/50000000000000000:ℚ) (3845806377995,3851169531160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523)⟩,⟨powerIntervalFromScaled (35555113890763913/40000000000000000:ℚ) (8417010362638,8419125933097), powerIntervalFromScaled (47243964199043587/50000000000000000:ℚ) (9203997223189,9205110640013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (25052867184171,25159615412279), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25261063709050,25369671055011)⟩,⟨powerIntervalFromScaled (62440452029315439/125000000000000000:ℚ) (3622418555137,3627786759512), powerIntervalFromScaled (548829723604403023/1000000000000000000:ℚ) (4157257201082,4162581945719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24816147213676,24920791442006), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123)⟩,⟨powerIntervalFromScaled (59481452398127939/125000000000000000:ℚ) (3374060186253,3379410350989), powerIntervalFromScaled (526435296215603023/1000000000000000000:ℚ) (3911452454128,3916810474797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238)⟩,⟨powerIntervalFromScaled (112058005069940439/125000000000000000:ℚ) (8522310479816,8524297961492), powerIntervalFromScaled (952921398327103023/1000000000000000000:ℚ) (9318827717640,9319786506712)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25261063709050,25369671055011), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25470185843326,25580668641146)⟩,⟨powerIntervalFromScaled (62952676169149227/125000000000000000:ℚ) (3665974623914,3671343382509), powerIntervalFromScaled (553320261119856849/1000000000000000000:ℚ) (4207113668365,4212429036692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25263126446292,25371752251941)⟩,⟨powerIntervalFromScaled (60178144732261727/125000000000000000:ℚ) (3432032292195,3437388983629), powerIntervalFromScaled (532428622199356849/1000000000000000000:ℚ) (3976770771044,3982122090188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785)⟩,⟨powerIntervalFromScaled (112998656063774227/125000000000000000:ℚ) (8627172477236,8629030519743), powerIntervalFromScaled (960902786783756849/1000000000000000000:ℚ) (9433235595847,9434038276820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25470185843326,25580668641146), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25680234152437,25792608782074)⟩,⟨powerIntervalFromScaled (101528447255371129/200000000000000000:ℚ) (3708872394490,3714240961211), powerIntervalFromScaled (557733712394639701/1000000000000000000:ℚ) (4256297156811,4261602431249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25263126446292,25371752251941), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946)⟩,⟨powerIntervalFromScaled (97387259314691129/200000000000000000:ℚ) (3489661709585,3495023473477), powerIntervalFromScaled (538359696081839701/1000000000000000000:ℚ) (4041746633479,4047089734018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274)⟩,⟨powerIntervalFromScaled (182290660231391129/200000000000000000:ℚ) (8731582284177,8733309601164), powerIntervalFromScaled (968823264914639701/1000000000000000000:ℚ) (9547206135686,9547851296068)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25680234152437,25792608782074), powerIntervalFromScaled (12523174631/8061952000:ℚ) (25891209200014,26005492087256)⟩,⟨powerIntervalFromScaled (511585918539840689/1000000000000000000:ℚ) (3751100208287,3756467879373), powerIntervalFromScaled (562069883787557179/1000000000000000000:ℚ) (4304795245452,4310089755202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25714393591767,25827076644018)⟩,⟨powerIntervalFromScaled (492384871027140689/1000000000000000000:ℚ) (3546934534170,3552299963876), powerIntervalFromScaled (544228339463757179/1000000000000000000:ℚ) (4106365595766,4111699012162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524)⟩,⟨powerIntervalFromScaled (918856030043140689/1000000000000000000:ℚ) (8835526005276,8837121373962), powerIntervalFromScaled (976682649914357179/1000000000000000000:ℚ) (9660724789151,9661211083857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (25891209200014,26005492087256), powerIntervalFromScaled (320548302059/205579776000:ℚ) (26103111547892,26219319164235)⟩,⟨powerIntervalFromScaled (515452279191488091/1000000000000000000:ℚ) (3792646652944,3798012766249), powerIntervalFromScaled (283164291648435337/500000000000000000:ℚ) (4352595754620,4357878874947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25714393591767,25827076644018), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451)⟩,⟨powerIntervalFromScaled (497770718366788091/1000000000000000000:ℚ) (3603837113509,3609204849561), powerIntervalFromScaled (275017187759235337/500000000000000000:ℚ) (4170613455854,4175935773691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090)⟩,⟨powerIntervalFromScaled (926197268194288091/1000000000000000000:ℚ) (8938989917645,8940452178357), powerIntervalFromScaled (492240380291185337/500000000000000000:ℚ) (9773777179575,9774103330480)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (26103111547892,26219319164235), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26315941756127,26434090618652)⟩,⟨powerIntervalFromScaled (519241142770630963/1000000000000000000:ℚ) (3833500558717,3838864492976), powerIntervalFromScaled (142627405133144357/250000000000000000:ℚ) (4399686742499,4404957894006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26169954277367,26286770702969)⟩,⟨powerIntervalFromScaled (503093677167030963/1000000000000000000:ℚ) (3660356040825,3665724770515), powerIntervalFromScaled (138944407241069357/250000000000000000:ℚ) (4234476249600,4239786105164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270)⟩,⟨powerIntervalFromScaled (933476850092530963/1000000000000000000:ℚ) (9041960468089,9043288523796), powerIntervalFromScaled (248054354323594357/250000000000000000:ℚ) (9886349098909,9886513894391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26315941756127,26434090618652), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26529700383006,26649807054256)⟩,⟨powerIntervalFromScaled (261476167640792527/500000000000000000:ℚ) (3873650995062,3879012169162), powerIntervalFromScaled (7182660083620867/12500000000000000:ℚ) (4446056501850,4451315149749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26169954277367,26286770702969), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748)⟩,⟨powerIntervalFromScaled (254176793702792527/500000000000000000:ℚ) (3716478149179,3721846606123), powerIntervalFromScaled (7018224075485867/12500000000000000:ℚ) (4297940245376,4303236325220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125)⟩,⟨powerIntervalFromScaled (470347305826442527/500000000000000000:ℚ) (9144424270441,9145617086285), powerIntervalFromScaled (12498655524707117/12500000000000000:ℚ) (9998426505130,9998428799614)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26529700383006,26649807054256), powerIntervalFromScaled (648340697929/411159552000:ℚ) (26744387985057,26866469072919)⟩,⟨powerIntervalFromScaled (263292842084718709/500000000000000000:ℚ) (3913087267397,3918445139633), powerIntervalFromScaled (144659488630472973/250000000000000000:ℚ) (4491693556893,4496939210269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26629814091900,26750840472433)⟩,⟨powerIntervalFromScaled (256775145219568709/500000000000000000:ℚ) (3772190505922,3777557469625), powerIntervalFromScaled (141768773618322973/250000000000000000:ℚ) (4360991938916,4366272979420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30992418046469,31155146108494)⟩,⟨powerIntervalFromScaled (473925195099218709/500000000000000000:ℚ) (9246368102968,9247424705795), powerIntervalFromScaled (251876414519847973/250000000000000000:ℚ) (10109834233221,10109995519729)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (26744387985057,26866469072919), powerIntervalFromScaled (325377697933/205579776000:ℚ) (26960005117065,27084077274650)⟩,⟨powerIntervalFromScaled (53014101829668831/100000000000000000:ℚ) (3951798914028,3957152981359), powerIntervalFromScaled (291292439158321617/500000000000000000:ℚ) (4536586660356,4541818871424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26629814091900,26750840472433), powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160)⟩,⟨powerIntervalFromScaled (51868362898098831/100000000000000000:ℚ) (3827480407451,3832844702858), powerIntervalFromScaled (286314481733821617/500000000000000000:ℚ) (4423618048425,4428882835354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30992418046469,31155146108494), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006)⟩,⟨powerIntervalFromScaled (95494402443788831/100000000000000000:ℚ) (9347778905908,9348698383788), powerIntervalFromScaled (507528445276121617/500000000000000000:ℚ) (10220716542923,10221042425278)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (26960005117065,27084077274650), powerIntervalFromScaled (217723364601/137053184000:ℚ) (27176552332081,27302632257602)⟩,⟨powerIntervalFromScaled (266809083960246541/500000000000000000:ℚ) (3989775703240,3995125500536), powerIntervalFromScaled (117290678773924949/200000000000000000:ℚ) (4580724790659,4585943154017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27093978586292,27219291955570)⟩,⟨powerIntervalFromScaled (261876723539296541/500000000000000000:ℚ) (3882335374205,3887695871251), powerIntervalFromScaled (115623872733284949/200000000000000000:ℚ) (4485805509925,4491052877970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31495824901619,31663557977101)⟩,⟨powerIntervalFromScaled (480987677221246541/500000000000000000:ℚ) (9448643779063,9449425280822), powerIntervalFromScaled (204509193163904949/200000000000000000:ℚ) (10331062234723,10331553663126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (217723364601/137053184000:ℚ) (27176552332081,27302632257602), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27394030181435,27522134618094)⟩,⟨powerIntervalFromScaled (537016964670106231/1000000000000000000:ℚ) (4027007630538,4032352729820), powerIntervalFromScaled (23609732738435141/40000000000000000:ℚ) (4624097149246,4629301301120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27093978586292,27219291955570), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830)⟩,⟨powerIntervalFromScaled (528759590091206231/1000000000000000000:ℚ) (3936743145916,3942098759063), powerIntervalFromScaled (23341845085379141/40000000000000000:ℚ) (4547541472807,4552770305133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31495824901619,31663557977101), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041)⟩,⟨powerIntervalFromScaled (968944221623906231/1000000000000000000:ℚ) (9548949979502,9549592714237), powerIntervalFromScaled (41198908470223141/40000000000000000:ℚ) (10440857970662,10441515831120)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27394030181435,27522134618094), powerIntervalFromScaled (657999489677/411159552000:ℚ) (27612439214748,27742584950613)⟩,⟨powerIntervalFromScaled (108067448304990197/200000000000000000:ℚ) (4063484916029,4068824925708), powerIntervalFromScaled (296977235415483809/500000000000000000:ℚ) (4666693158053,4671882775541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27562453274140,27692131115649)⟩,⟨powerIntervalFromScaled (106740380933850197/200000000000000000:ℚ) (3990691677089,3996041364864), powerIntervalFromScaled (294454543667283809/500000000000000000:ℚ) (4608813295615,4614022523391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32003590284178,32176409818923)⟩,⟨powerIntervalFromScaled (195170093742510197/200000000000000000:ℚ) (9648684919330,9649188155933), powerIntervalFromScaled (518668478830983809/500000000000000000:ℚ) (10550090566656,10550915681449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (657999489677/411159552000:ℚ) (27612439214748,27742584950613), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27831779979943,27963983847836)⟩,⟨powerIntervalFromScaled (16986838524793071/31250000000000000:ℚ) (4099198001950,4104532566058), powerIntervalFromScaled (149396667789478939/250000000000000000:ℚ) (4708502457102,4713677257406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27562453274140,27692131115649), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299)⟩,⟨powerIntervalFromScaled (16830632460393071/31250000000000000:ℚ) (4044169132699,4049511897219), powerIntervalFromScaled (148552019776053939/250000000000000000:ℚ) (4669608542005,4674797143937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32003590284178,32176409818923), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699)⟩,⟨powerIntervalFromScaled (30709185616761821/31250000000000000:ℚ) (9747836163542,9748199230215), powerIntervalFromScaled (261159633561053939/250000000000000000:ℚ) (10658746990387,10659740118545)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27831779979943,27963983847836), powerIntervalFromScaled (662828885551/411159552000:ℚ) (28052053023255,28186331900633)⟩,⟨powerIntervalFromScaled (546741574092227841/1000000000000000000:ℚ) (4134137550331,4139466347749), powerIntervalFromScaled (601139741034502483/1000000000000000000:ℚ) (4749514902217,4754674641877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299), powerIntervalFromScaled (649651937/403097600:ℚ) (28035243632258,28169363876629)⟩,⟨powerIntervalFromScaled (543394441451527841/1000000000000000000:ℚ) (4097163884101,4102498770596), powerIntervalFromScaled (599442938634102483/1000000000000000000:ℚ) (4729914976909,4735081978762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32515719360679,32693707226185)⟩,⟨powerIntervalFromScaled (989474480000827841/1000000000000000000:ℚ) (9846391427966,9846613711737), powerIntervalFromScaled (1051877273589702483/1000000000000000000:ℚ) (10766814359284,10767976197060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (662828885551/411159552000:ℚ) (28052053023255,28186331900633), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (274912651162637231/500000000000000000:ℚ) (4168294440765,4173617184442), powerIntervalFromScaled (604613503446256127/1000000000000000000:ℚ) (4789720562860,4794865036980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28035243632258,28169363876629), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (274072181612787231/500000000000000000:ℚ) (4149664505120,4154990601451), powerIntervalFromScaled (604613503446256127/1000000000000000000:ℚ) (4789720562860,4794865036980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32515719360679,32693707226185), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (498095968033837231/500000000000000000:ℚ) (9944338577244,9944419523480), powerIntervalFromScaled (1059053009145756127/1000000000000000000:ℚ) (10874279938570,10875611119912)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T12Pack4Fast.wy smallRowParametersB6T12Pack4Fast.wz smallRowParametersB6T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(6969149273129/8000000000000:ℚ),(4613173273129/8000000000000:ℚ),(-21761/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (409375663/1284873600:ℚ) (835752538121,845366605764)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (177275061544955673/200000000000000000:ℚ) (8382364866131,8384522161590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (177275061544955673/200000000000000000:ℚ) (8382364866131,8384522161590)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348), powerIntervalFromScaled (7463809213/25697472000:ℚ) (683694644412,692199811472)⟩,⟨powerIntervalFromScaled (806142313293988151/1000000000000000000:ℚ) (7295982919371,7299338033739), powerIntervalFromScaled (112233518648209323/125000000000000000:ℚ) (8541845591754,8543809101501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (835752538121,845366605764), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1174843928330,1186495191245)⟩,⟨powerIntervalFromScaled (756712775316688151/1000000000000000000:ℚ) (6650903302882,6654860108457), powerIntervalFromScaled (107070860735771823/125000000000000000:ℚ) (7973192404190,7975826463852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410)⟩,⟨powerIntervalFromScaled (733455628100188151/1000000000000000000:ℚ) (6353995779675,6358199387437), powerIntervalFromScaled (104926409048309323/125000000000000000:ℚ) (7740659141298,7743550612276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (683694644412,692199811472), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722)⟩,⟨powerIntervalFromScaled (836194150867809201/1000000000000000000:ℚ) (7697296251886,7700234608325), powerIntervalFromScaled (185018849499271719/200000000000000000:ℚ) (8923420148286,8924902551738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1174843928330,1186495191245), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1576844465560,1590324258670)⟩,⟨powerIntervalFromScaled (779552869673009201/1000000000000000000:ℚ) (6946628621119,6950320402345), powerIntervalFromScaled (175195863820911719/200000000000000000:ℚ) (8238926659512,8241254474477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527)⟩,⟨powerIntervalFromScaled (749352505887309201/1000000000000000000:ℚ) (6556476351940,6560513785710), powerIntervalFromScaled (170566813106391719/200000000000000000:ℚ) (7922411232476,7925102359500)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860)⟩,⟨powerIntervalFromScaled (870532344432782913/1000000000000000000:ℚ) (8164085724576,8166501070406), powerIntervalFromScaled (915242174271479593/1000000000000000000:ℚ) (8784734247891,8786394316499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1576844465560,1590324258670), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1801901547449,1816188280946)⟩,⟨powerIntervalFromScaled (810521875524182913/1000000000000000000:ℚ) (7354043504937,7357340273323), powerIntervalFromScaled (858874251293879593/1000000000000000000:ℚ) (8004633035788,8007231526451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366)⟩,⟨powerIntervalFromScaled (776487403982182913/1000000000000000000:ℚ) (6906702003860,6910430655391), powerIntervalFromScaled (828778776502279593/1000000000000000000:ℚ) (7597640208759,7600684964756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665)⟩,⟨powerIntervalFromScaled (436377466106290517/500000000000000000:ℚ) (8194597773691,8196977554033), powerIntervalFromScaled (114611771543014613/125000000000000000:ℚ) (8807941131933,8809571691900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1801901547449,1816188280946), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2043225188016,2058232824258)⟩,⟨powerIntervalFromScaled (404771175776640517/500000000000000000:ℚ) (7341045152213,7344355041051), powerIntervalFromScaled (107141490914989613/125000000000000000:ℚ) (7980888153169,7983513523244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836)⟩,⟨powerIntervalFromScaled (385714632297740517/500000000000000000:ℚ) (6840980984033,6844769592486), powerIntervalFromScaled (102899372152664613/125000000000000000:ℚ) (7522870693233,7525994029264)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023)⟩,⟨powerIntervalFromScaled (435422725197671109/500000000000000000:ℚ) (8168381914461,8170792262595), powerIntervalFromScaled (91446080112066269/100000000000000000:ℚ) (8773764451394,8775438437548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2043225188016,2058232824258), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2300976421440,2316608605646)⟩,⟨powerIntervalFromScaled (402301984766521109/500000000000000000:ℚ) (7275623430632,7278998845434), powerIntervalFromScaled (85146886665436269/100000000000000000:ℚ) (7903864769698,7906576621000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339)⟩,⟨powerIntervalFromScaled (381082871531871109/500000000000000000:ℚ) (6721135900925,6725031468770), powerIntervalFromScaled (81344314377646269/100000000000000000:ℚ) (7392852122495,7396109518805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531)⟩,⟨powerIntervalFromScaled (172963833343647291/200000000000000000:ℚ) (8085819811156,8088325624398), powerIntervalFromScaled (907960228482030903/1000000000000000000:ℚ) (8682670470370,8684459254764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2300976421440,2316608605646), powerIntervalFromScaled (404486717/755808000:ℚ) (2575308920910,2591459371654)⟩,⟨powerIntervalFromScaled (159145519401187291/200000000000000000:ℚ) (7158499884423,7161990463649), powerIntervalFromScaled (841909752420230903/1000000000000000000:ℚ) (7774388751856,7777243508425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859)⟩,⟨powerIntervalFromScaled (149743154497087291/200000000000000000:ℚ) (6548327623302,6552371922540), powerIntervalFromScaled (799545790373230903/1000000000000000000:ℚ) (7208807132006,7212248584878)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363)⟩,⟨powerIntervalFromScaled (170939108144468469/200000000000000000:ℚ) (7947721848403,7950384590695), powerIntervalFromScaled (897415890294170461/1000000000000000000:ℚ) (8535551849537,8537523089574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2575308920910,2591459371654), powerIntervalFromScaled (57792711071/102789888000:ℚ) (2866369702278,2882922568125)⟩,⟨powerIntervalFromScaled (156587567509228469/200000000000000000:ℚ) (6990801159537,6994451760059), powerIntervalFromScaled (828483972159670461/1000000000000000000:ℚ) (7593686801578,7596735739395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3384340565590,3401279972405)⟩,⟨powerIntervalFromScaled (146220419423628469/200000000000000000:ℚ) (6324189797633,6328417080099), powerIntervalFromScaled (781530222869470461/1000000000000000000:ℚ) (6972421564067,6976089348870)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854)⟩,⟨powerIntervalFromScaled (840498774533963691/1000000000000000000:ℚ) (7755334772696,7758210295625), powerIntervalFromScaled (11035716313839963/12500000000000000:ℚ) (8333737703651,8335953210794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57792711071/102789888000:ℚ) (2866369702278,2882922568125), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3174299728791,3191129915517)⟩,⟨powerIntervalFromScaled (766263645567663691/1000000000000000000:ℚ) (6774069067093,6777917773771), powerIntervalFromScaled (10140331454139963/12500000000000000:ℚ) (7363398637629,7366685942290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3384340565590,3401279972405), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644)⟩,⟨powerIntervalFromScaled (709351881154963691/1000000000000000000:ℚ) (6050847771699,6055282496227), powerIntervalFromScaled (9492867874999963/12500000000000000:ℚ) (6685863821803,6689790278708)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699)⟩,⟨powerIntervalFromScaled (158027735175606097/200000000000000000:ℚ) (7085063489047,7088624855114), powerIntervalFromScaled (218007196695827149/250000000000000000:ℚ) (8184625168978,8187016591834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3174299728791,3191129915517), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3841304182765,3858278242262)⟩,⟨powerIntervalFromScaled (142306434224346097/200000000000000000:ℚ) (6078075462278,6082490317285), powerIntervalFromScaled (199471689510877149/250000000000000000:ℚ) (7186934576899,7190397451956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959)⟩,⟨powerIntervalFromScaled (128741037550406097/200000000000000000:ℚ) (5249478727215,5254414633909), powerIntervalFromScaled (185247714179702149/250000000000000000:ℚ) (6449722359882,6453848559450)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (411071353781112769/500000000000000000:ℚ) (7508806568484,7511944564752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3841304182765,3858278242262), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5383384509277,5398769385932)⟩,⟨powerIntervalFromScaled (575179803643827943/1000000000000000000:ℚ) (4452476174802,4457733035905), powerIntervalFromScaled (371779790861862769/500000000000000000:ℚ) (6482458484265,6486557735541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (337846119272612769/500000000000000000:ℚ) (5635455058166,5640170285860)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213)⟩,⟨powerIntervalFromScaled (2819805520787/10000000000000:ℚ) (1569245847831,1573489789420), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5383384509277,5398769385932), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9324645474644,9327650649497)⟩,⟨powerIntervalFromScaled (1949249350503/10000000000000:ℚ) (914328600280,917523827179), powerIntervalFromScaled (129162290942731531/200000000000000000:ℚ) (5274626790753,5279549547221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (195886748063/5000000000000:ℚ) (87430385071,88036771674), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534964130493011849/1000000000000000000:ℚ) (4004506884505,4009854883293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9324645474644,9327650649497), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14424906595147,14449394352156)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (447553158094411849/1000000000000000000:ℚ) (3084598332922,3089893651140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (498512344160730903/1000000000000000000:ℚ) (3611694962543,3617062913651)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61255850493155673/200000000000000000:ℚ) (1770961214721,1775437557212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14424906595147,14449394352156), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17423969627241,17468818282594)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (73721415495675673/200000000000000000:ℚ) (2322195087199,2327144898700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412)⟩,⟨powerIntervalFromScaled (14157744160954209/100000000000000000:ℚ) (572711303233,575104920265), powerIntervalFromScaled (130573229352035673/200000000000000000:ℚ) (5359133666048,5364010957287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9994577901493139/20000000000000000:ℚ) (3624596572960,3629964823113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17423969627241,17468818282594), powerIntervalFromScaled (720253777/513949440:ℚ) (20729112950221,20799187472713)⟩,⟨powerIntervalFromScaled (1783404207752221/200000000000000000:ℚ) (10028765407,10130260581), powerIntervalFromScaled (10911039520083139/20000000000000000:ℚ) (4120984770909,4126315789892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757)⟩,⟨powerIntervalFromScaled (58207846168292221/200000000000000000:ℚ) (1643542533884,1647876237002), powerIntervalFromScaled (17635814544171139/20000000000000000:ℚ) (8319012757023,8321245810020)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039)⟩,⟨powerIntervalFromScaled (179635196867501519/1000000000000000000:ℚ) (811338871132,814316091530), powerIntervalFromScaled (98101440058319511/200000000000000000:ℚ) (3527164043753,3532528361569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20729112950221,20799187472713), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22497714627264,22582326074311)⟩,⟨powerIntervalFromScaled (225095765284301519/1000000000000000000:ℚ) (1128593078445,1132189407107), powerIntervalFromScaled (105298582083759511/200000000000000000:ℚ) (3912078731829,3917436695753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252)⟩,⟨powerIntervalFromScaled (558539409351701519/1000000000000000000:ℚ) (4265295348983,4270598686776), powerIntervalFromScaled (178098144782579511/200000000000000000:ℚ) (8439363196003,8441451735730)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23107177832710,23196951802867)⟩,⟨powerIntervalFromScaled (152552921665146059/500000000000000000:ℚ) (1761044023664,1765509757513), powerIntervalFromScaled (14792917603756821/31250000000000000:ℚ) (3348383653871,3353730465106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22497714627264,22582326074311), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23411231837030,23503609517120)⟩,⟨powerIntervalFromScaled (170396414063746059/500000000000000000:ℚ) (2070383693923,2075144081758), powerIntervalFromScaled (7875611480398723/15625000000000000:ℚ) (3670423935719,3675792708293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471)⟩,⟨powerIntervalFromScaled (350814166050746059/500000000000000000:ℚ) (5954707219457,5959210669235), powerIntervalFromScaled (27573813702519321/31250000000000000:ℚ) (8326899133558,8329122794077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23107177832710,23196951802867), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852)⟩,⟨powerIntervalFromScaled (33789076710313411/100000000000000000:ℚ) (2044641709532,2049380301236), powerIntervalFromScaled (255874849684113263/500000000000000000:ℚ) (3752857195741,3758224814486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23411231837030,23503609517120), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24344303691107,24444785671816)⟩,⟨powerIntervalFromScaled (36829616753513411/100000000000000000:ℚ) (2319330129864,2324278018997), powerIntervalFromScaled (268413103732313263/500000000000000000:ℚ) (4024915094164,4030260470843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176)⟩,⟨powerIntervalFromScaled (74326338255753411/100000000000000000:ℚ) (6478681013767,6482783386965), powerIntervalFromScaled (464886221650313263/500000000000000000:ℚ) (8989514556290,8990911181168)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25106523341219,25213749928617)⟩,⟨powerIntervalFromScaled (74039017400411129/200000000000000000:ℚ) (2336845640246,2341805201681), powerIntervalFromScaled (27483787339513587/50000000000000000:ℚ) (4166635838927,4171958886018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24344303691107,24444785671816), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25296986884069,25405915823315)⟩,⟨powerIntervalFromScaled (79010804210991129/200000000000000000:ℚ) (2569942334631,2575039526611), powerIntervalFromScaled (28444616813003587/50000000000000000:ℚ) (4381452267932,4386728141597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066)⟩,⟨powerIntervalFromScaled (156888914887511129/200000000000000000:ℚ) (7010491978528,7014124090708), powerIntervalFromScaled (48838051576758587/50000000000000000:ℚ) (9661859047217,9662343744726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25106523341219,25213749928617), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854)⟩,⟨powerIntervalFromScaled (201005246895392527/500000000000000000:ℚ) (2636416123982,2641546783170), powerIntervalFromScaled (587141997847357179/1000000000000000000:ℚ) (4588595639212,4593811467890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25296986884069,25405915823315), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26269337262818,26387060351054)⟩,⟨powerIntervalFromScaled (210528424037892527/500000000000000000:ℚ) (2821138506528,2826349511740), powerIntervalFromScaled (600226710167357179/1000000000000000000:ℚ) (4738965208579,4744128871811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351)⟩,⟨powerIntervalFromScaled (412581590913342527/500000000000000000:ℚ) (7549199104562,7552294893329), powerIntervalFromScaled (1023317865097057179/1000000000000000000:ℚ) (10342456801641,10342965423247)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713)⟩,⟨powerIntervalFromScaled (433329002291906231/1000000000000000000:ℚ) (2942238198648,2947492223430), powerIntervalFromScaled (156034830825322973/250000000000000000:ℚ) (5017697592151,5022746321385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26269337262818,26387060351054), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27261409853859,27388278757972)⟩,⟨powerIntervalFromScaled (446295457743806231/1000000000000000000:ℚ) (3071925264982,3077217302495), powerIntervalFromScaled (157704730756797973/250000000000000000:ℚ) (5096452789347,5101464898679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613)⟩,⟨powerIntervalFromScaled (865410816836806231/1000000000000000000:ℚ) (8093913859665,8096410367991), powerIntervalFromScaled (267358349622822973/250000000000000000:ℚ) (11030333606686,11031913458209)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713), powerIntervalFromScaled (3231915337/2015488000:ℚ) (27731430887971,27862692147666)⟩,⟨powerIntervalFromScaled (15683057506330571/31250000000000000:ℚ) (3647209186427,3652577799303), powerIntervalFromScaled (302982595268133809/500000000000000000:ℚ) (4805394078928,4810532468519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27261409853859,27388278757972), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27764858956855,27896434027938)⟩,⟨powerIntervalFromScaled (7944935886007473/15625000000000000:ℚ) (3717786374905,3723154810678), powerIntervalFromScaled (304669689281733809/500000000000000000:ℚ) (4844590174965,4849713022777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645)⟩,⟨powerIntervalFromScaled (14732723714244973/15625000000000000:ℚ) (9175724001965,9176875171666), powerIntervalFromScaled (527914301417083809/500000000000000000:ℚ) (10825948785164,10827203613439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (27731430887971,27862692147666), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (258881544398437231/500000000000000000:ℚ) (3817546776846,3822911637972), powerIntervalFromScaled (623469520779802483/1000000000000000000:ℚ) (5009821784025,5014874076743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27764858956855,27896434027938), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (260552947842637231/500000000000000000:ℚ) (3853658293006,3859020917763), powerIntervalFromScaled (623469520779802483/1000000000000000000:ℚ) (5009821784025,5014874076743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (481643177858087231/500000000000000000:ℚ) (9467488032070,9468243581852), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (51813019/171316480:ℚ) (746428597318,755408508687)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577)⟩,⟨powerIntervalFromScaled (61644505091392221/200000000000000000:ℚ) (1787423695292,1791917469290), powerIntervalFromScaled (11642554194175139/20000000000000000:ℚ) (4531379501477,4536613305049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (746428597318,755408508687), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1342659861977,1355141345864)⟩,⟨powerIntervalFromScaled (77277184745652221/200000000000000000:ℚ) (2487868676612,2492921078933), powerIntervalFromScaled (12927407380021139/20000000000000000:ℚ) (5281306407078,5286225641287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432), powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117)⟩,⟨powerIntervalFromScaled (74006536300592221/200000000000000000:ℚ) (2335345992261,2340304561853), powerIntervalFromScaled (12769837117001139/20000000000000000:ℚ) (5187397294541,5192364910778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (41506074721934209/100000000000000000:ℚ) (2762558655299,2767746148536), powerIntervalFromScaled (132989793782235673/200000000000000000:ℚ) (5504854836283,5509649183430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1342659861977,1355141345864), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648)⟩,⟨powerIntervalFromScaled (50454288852364209/100000000000000000:ℚ) (3675791831354,3681160610325), powerIntervalFromScaled (148567852604255673/200000000000000000:ℚ) (6473273369747,6477380206549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (47656955343904209/100000000000000000:ℚ) (3381510093876,3386861178176), powerIntervalFromScaled (145311450892435673/200000000000000000:ℚ) (6266757927692,6271030249876)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007)⟩,⟨powerIntervalFromScaled (519690506040488151/1000000000000000000:ℚ) (3838355056601,3843718689597), powerIntervalFromScaled (79722101681659323/125000000000000000:ℚ) (5178900665602,5183872537729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2598179999104,2614367355464)⟩,⟨powerIntervalFromScaled (613925558894788151/1000000000000000000:ℚ) (4898026579632,4903127495190), powerIntervalFromScaled (90888893798334323/125000000000000000:ℚ) (6273748475339,6278015356191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083)⟩,⟨powerIntervalFromScaled (578901120832888151/1000000000000000000:ℚ) (4494682464856,4499927243520), powerIntervalFromScaled (87399972001484323/125000000000000000:ℚ) (5924578099975,5929102623478)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107)⟩,⟨powerIntervalFromScaled (555459342629309201/1000000000000000000:ℚ) (4230928994825,4236239579637), powerIntervalFromScaled (614028684394264319/1000000000000000000:ℚ) (4899230289181,4904330700871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2598179999104,2614367355464), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2850977536893,2867512665484)⟩,⟨powerIntervalFromScaled (651834028991609201/1000000000000000000:ℚ) (5346743588579,5351627668003), powerIntervalFromScaled (708184342348664319/1000000000000000000:ℚ) (6036283337719,6040728617458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359)⟩,⟨powerIntervalFromScaled (612967591404109201/1000000000000000000:ℚ) (4886849390872,4891954964556), powerIntervalFromScaled (673205226521164319/1000000000000000000:ℚ) (5605135640826,5609869633397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688)⟩,⟨powerIntervalFromScaled (277439063999199379/500000000000000000:ℚ) (4224453870585,4229765775375), powerIntervalFromScaled (122407137624531719/200000000000000000:ℚ) (4875984066247,4881094132365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2850977536893,2867512665484), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3116473946268,3133262987147)⟩,⟨powerIntervalFromScaled (326615550226249379/500000000000000000:ℚ) (5363516930979,5368391810744), powerIntervalFromScaled (141673191649651719/200000000000000000:ℚ) (6038548171185,6042991812902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543)⟩,⟨powerIntervalFromScaled (305154768156449379/500000000000000000:ℚ) (4855878603102,4860996888994), powerIntervalFromScaled (133906614484331719/200000000000000000:ℚ) (5560462794661,5565223999618)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4246905926622,4263699533383)⟩,⟨powerIntervalFromScaled (565770750280482913/1000000000000000000:ℚ) (4346325021071,4351609679323), powerIntervalFromScaled (595313673064550771/1000000000000000000:ℚ) (4682324756909,4687508898223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3116473946268,3133262987147), powerIntervalFromScaled (4901722849/8223191040:ℚ) (3254012129222,3270891089435)⟩,⟨powerIntervalFromScaled (665051594675282913/1000000000000000000:ℚ) (5506097812458,5510891427709), powerIntervalFromScaled (693657493303050771/1000000000000000000:ℚ) (5856000952571,5860572607836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3704195019464,3721186437614)⟩,⟨powerIntervalFromScaled (620022059857382913/1000000000000000000:ℚ) (4969347149085,4974417469615), powerIntervalFromScaled (650755249603050771/1000000000000000000:ℚ) (5333803065235,5338694189740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4246905926622,4263699533383), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430)⟩,⟨powerIntervalFromScaled (281354184703812257/500000000000000000:ℚ) (4311951088326,4317243942099), powerIntervalFromScaled (591868105187679593/1000000000000000000:ℚ) (4642730976974,4647928840787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4901722849/8223191040:ℚ) (3254012129222,3270891089435), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3394758138752,3411701366553)⟩,⟨powerIntervalFromScaled (331437922447662257/500000000000000000:ℚ) (5479764732828,5484573766067), powerIntervalFromScaled (691157484927679593/1000000000000000000:ℚ) (5825150030960,5829742508604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3704195019464,3721186437614), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812)⟩,⟨powerIntervalFromScaled (307842241534712257/500000000000000000:ℚ) (4918570042711,4923662299815), powerIntervalFromScaled (646139195903479593/1000000000000000000:ℚ) (5278543319879,5283464012599)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991)⟩,⟨powerIntervalFromScaled (279391338789990517/500000000000000000:ℚ) (4268013401173,4273316148525), powerIntervalFromScaled (587560042083354017/1000000000000000000:ℚ) (4593376034130,4598590313749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3394758138752,3411701366553), powerIntervalFromScaled (42457489033/68526592000:ℚ) (3538722634267,3555703769695)⟩,⟨powerIntervalFromScaled (329897628504790517/500000000000000000:ℚ) (5442548808185,5447379316577), powerIntervalFromScaled (687753750907254017/1000000000000000000:ℚ) (5783229840974,5787850230194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4032863848025,4049776064569)⟩,⟨powerIntervalFromScaled (305194013761090517/500000000000000000:ℚ) (4856792263803,4861910178789), powerIntervalFromScaled (640564902057154017/1000000000000000000:ℚ) (5212055561727,5217010712104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487)⟩,⟨powerIntervalFromScaled (553997126857776577/1000000000000000000:ℚ) (4214644908040,4219958784851), powerIntervalFromScaled (72799164613502113/125000000000000000:ℚ) (4534404542024,4539637421510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42457489033/68526592000:ℚ) (3538722634267,3555703769695), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3685916105541,3702908089800)⟩,⟨powerIntervalFromScaled (655813003426476577/1000000000000000000:ℚ) (5394559162952,5399416815513), powerIntervalFromScaled (85431227329764613/125000000000000000:ℚ) (5730360248625,5735015207976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4032863848025,4049776064569), powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832)⟩,⟨powerIntervalFromScaled (604135684523276577/1000000000000000000:ℚ) (4784183881326,4789330486952), powerIntervalFromScaled (79254462157789613/125000000000000000:ℚ) (5134518073999,5139511845959)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204)⟩,⟨powerIntervalFromScaled (266136389538621109/500000000000000000:ℚ) (3975067982548,3980419496367), powerIntervalFromScaled (58532231517436269/100000000000000000:ℚ) (4567805673176,4573028154171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3685916105541,3702908089800), powerIntervalFromScaled (263954041/403097600:ℚ) (3990031121014,4006960876343)⟩,⟨powerIntervalFromScaled (317784371231671109/500000000000000000:ℚ) (5152690678341,5157675550673), powerIntervalFromScaled (68719977490186269/100000000000000000:ℚ) (5776416176007,5781041060192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344)⟩,⟨powerIntervalFromScaled (289593935231621109/500000000000000000:ℚ) (4497939936266,4503183758322), powerIntervalFromScaled (63550547352626269/100000000000000000:ℚ) (5151940291164,5156925532833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925)⟩,⟨powerIntervalFromScaled (103574881535767291/200000000000000000:ℚ) (3818747594491,3824112389231), powerIntervalFromScaled (569611573038430903/1000000000000000000:ℚ) (4389558523127,4394832311158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (3990031121014,4006960876343), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4307183925109,4323935052196)⟩,⟨powerIntervalFromScaled (124496005790347291/200000000000000000:ℚ) (4998194106790,5003251627561), powerIntervalFromScaled (673004282462830903/1000000000000000000:ℚ) (5602688172172,5607423669087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (112235323816807291/200000000000000000:ℚ) (4294790274195,4300087070175), powerIntervalFromScaled (616584135932330903/1000000000000000000:ℚ) (4929088106129,4934175881739)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312)⟩,⟨powerIntervalFromScaled (92966135645488469/200000000000000000:ℚ) (3260352747439,3265685867508), powerIntervalFromScaled (7030098705382463/12500000000000000:ℚ) (4308583061726,4313876697073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4307183925109,4323935052196), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4980914155493,4996937828345)⟩,⟨powerIntervalFromScaled (114307262304828469/200000000000000000:ℚ) (4411274854569,4416542947829), powerIntervalFromScaled (8339313675601213/12500000000000000:ℚ) (5531473096702,5536251681084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5700261635004,5715045581078)⟩,⟨powerIntervalFromScaled (99945107250168469/200000000000000000:ℚ) (3624560932353,3629929181772), powerIntervalFromScaled (7572215192011213/12500000000000000:ℚ) (4803213438930,4808352679524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954)⟩,⟨powerIntervalFromScaled (83402330930506097/200000000000000000:ℚ) (2781575642390,2786770965227), powerIntervalFromScaled (127579999969902149/250000000000000000:ℚ) (3737528632646,3742896667555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4980914155493,4996937828345), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5707707882367,5722476714841)⟩,⟨powerIntervalFromScaled (105022464772766097/200000000000000000:ℚ) (3897080218610,3902439501271), powerIntervalFromScaled (154306328843327149/250000000000000000:ℚ) (4936588631143,4941673190972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5700261635004,5715045581078), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6541767604576,6554573579747)⟩,⟨powerIntervalFromScaled (88380527474646097/200000000000000000:ℚ) (3027791339342,3033071354508), powerIntervalFromScaled (136322641855552149/250000000000000000:ℚ) (4118096287539,4123427786211)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (224276854927512769/500000000000000000:ℚ) (3094692058318,3099989935168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5707707882367,5722476714841), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (381730885946527943/1000000000000000000:ℚ) (2444141925440,2449168859917), powerIntervalFromScaled (278459605881762769/500000000000000000:ℚ) (4247206758253,4252513961017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6541767604576,6554573579747), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (236756619771312769/500000000000000000:ℚ) (3349831219711,3355178227625)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (796751069/755808000:ℚ) (11206967899504,11212881686151)⟩,⟨powerIntervalFromScaled (64018313849/10000000000000:ℚ) (6175958062,6242873319), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539), powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259109768905230903/1000000000000000000:ℚ) (1386591402901,1390592292214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11206967899504,11212881686151), powerIntervalFromScaled (9834744761/8565824000:ℚ) (13476804374746,13495434254358)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (166170820000030903/1000000000000000000:ℚ) (723936521327,726713803619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497)⟩,⟨powerIntervalFromScaled (28292401877482913/1000000000000000000:ℚ) (54306309427,54720947121), powerIntervalFromScaled (375054209313930903/1000000000000000000:ℚ) (2381855226151,2386843906600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (60031351225188151/1000000000000000000:ℚ) (163234680353,164217231665), powerIntervalFromScaled (83993732306811719/200000000000000000:ℚ) (2810478429495,2815685289287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9834744761/8565824000:ℚ) (13476804374746,13495434254358), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15972804586672,16007472264375)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67766187675011719/200000000000000000:ℚ) (2052970092649,2057715787599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (175226014522788151/1000000000000000000:ℚ) (782370996097,785283552937), powerIntervalFromScaled (117750732669731719/200000000000000000:ℚ) (4607033927930,4612243741853)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011)⟩,⟨powerIntervalFromScaled (112371252240328563/500000000000000000:ℚ) (1126002832531,1129594692324), powerIntervalFromScaled (86153965004015673/200000000000000000:ℚ) (2916851921562,2922097540692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15972804586672,16007472264375), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17306519264596,17350522305780)⟩,⟨powerIntervalFromScaled (72081427913378563/500000000000000000:ℚ) (588076255034,590511289673), powerIntervalFromScaled (71355495959395673/200000000000000000:ℚ) (2213981680180,2218855240614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242)⟩,⟨powerIntervalFromScaled (196155064909928563/500000000000000000:ℚ) (2543870749785,2548954134245), powerIntervalFromScaled (125742223768635673/200000000000000000:ℚ) (5071559021058,5076582898646)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332)⟩,⟨powerIntervalFromScaled (77669616373645279/250000000000000000:ℚ) (1808298065994,1812813625066), powerIntervalFromScaled (423251004312259183/1000000000000000000:ℚ) (2842671659494,2847890859363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17306519264596,17350522305780), powerIntervalFromScaled (134919822691/102789888000:ℚ) (17994956322891,18043968097112)⟩,⟨powerIntervalFromScaled (59305251372295279/250000000000000000:ℚ) (1218630910499,1222377315292), powerIntervalFromScaled (353146224390259183/1000000000000000000:ℚ) (2181093455131,2185942328763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875)⟩,⟨powerIntervalFromScaled (126780565688495279/250000000000000000:ℚ) (3703315966377,3708684598921), powerIntervalFromScaled (636461050466559183/1000000000000000000:ℚ) (5163277381694,5168257026339)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908)⟩,⟨powerIntervalFromScaled (33279898854454209/100000000000000000:ℚ) (1999723542782,2004422965117), powerIntervalFromScaled (112421364600157789/250000000000000000:ℚ) (3106121887140,3111422603338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134919822691/102789888000:ℚ) (17994956322891,18043968097112), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18697835638476,18752087942310)⟩,⟨powerIntervalFromScaled (26321296657754209/100000000000000000:ℚ) (1418832149719,1422878370687), powerIntervalFromScaled (95919877135207789/250000000000000000:ℚ) (2462416303146,2467454018878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875), powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719)⟩,⟨powerIntervalFromScaled (54435940521874209/100000000000000000:ℚ) (4107812444851,4113145627356), powerIntervalFromScaled (169656771195432789/250000000000000000:ℚ) (5671300574444,5675993310542)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317)⟩,⟨powerIntervalFromScaled (176798119917534777/500000000000000000:ℚ) (2185160776768,2190012742441), powerIntervalFromScaled (9496414283291139/20000000000000000:ℚ) (3363371721589,3368720525100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18697835638476,18752087942310), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19415198262004,19474926161638)⟩,⟨powerIntervalFromScaled (144044900316084777/500000000000000000:ℚ) (1619232866481,1623537750705), powerIntervalFromScaled (8262516897933139/20000000000000000:ℚ) (2743738511945,2748918068596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231)⟩,⟨powerIntervalFromScaled (290363936673934777/500000000000000000:ℚ) (4515447114469,4520685736414), powerIntervalFromScaled (14399170525119139/20000000000000000:ℚ) (6183667469958,6188003594675)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803)⟩,⟨powerIntervalFromScaled (397372253413685147/1000000000000000000:ℚ) (2592034897522,2597143487508), powerIntervalFromScaled (231930902805723427/500000000000000000:ℚ) (3250415636274,3255746994813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19415198262004,19474926161638), powerIntervalFromScaled (281913135067/205579776000:ℚ) (19779323477456,19841878335524)⟩,⟨powerIntervalFromScaled (336154455281685147/1000000000000000000:ℚ) (2029289016613,2034014384145), powerIntervalFromScaled (202201186741773427/500000000000000000:ℚ) (2659395928274,2664537584998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486)⟩,⟨powerIntervalFromScaled (640531344921285147/1000000000000000000:ℚ) (5211656115016,5216611468689), powerIntervalFromScaled (358636242339873427/500000000000000000:ℚ) (6149945787660,6154307343281)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819)⟩,⟨powerIntervalFromScaled (407242870030482113/1000000000000000000:ℚ) (2686767615428,2691921993672), powerIntervalFromScaled (474953704896970927/1000000000000000000:ℚ) (3364749971826,3370098953643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281913135067/205579776000:ℚ) (19779323477456,19841878335524), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20147084642188,20212526433161)⟩,⟨powerIntervalFromScaled (348248069957082113/1000000000000000000:ℚ) (2136978544286,2141793165532), powerIntervalFromScaled (417783133731170927/1000000000000000000:ℚ) (2789107221627,2794305592828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345)⟩,⟨powerIntervalFromScaled (658587286744282113/1000000000000000000:ℚ) (5427977499308,5432816315056), powerIntervalFromScaled (736754055049570927/1000000000000000000:ℚ) (6395842823051,6400012848366)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543)⟩,⟨powerIntervalFromScaled (10419369941188347/25000000000000000:ℚ) (2779264614765,2784458996266), powerIntervalFromScaled (485708892459737637/1000000000000000000:ℚ) (3476800598428,3482161351437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20147084642188,20212526433161), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20518486721353,20586875817272)⟩,⟨powerIntervalFromScaled (9001389871433347/25000000000000000:ℚ) (2243804953914,2248700283793), powerIntervalFromScaled (430880724132637637/1000000000000000000:ℚ) (2917950564048,2923196553602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384)⟩,⟨powerIntervalFromScaled (16910480082135847/25000000000000000:ℚ) (5644327330500,5649037022069), powerIntervalFromScaled (756015931543837637/1000000000000000000:ℚ) (6641945000453,6645909539546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350)⟩,⟨powerIntervalFromScaled (212983041506312461/500000000000000000:ℚ) (2869388686517,2874617723230), powerIntervalFromScaled (124031306355308163/250000000000000000:ℚ) (3586421751287,3591788921577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20518486721353,20586875817272), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20893534644810,20964931812910)⟩,⟨powerIntervalFromScaled (185787593041912461/500000000000000000:ℚ) (2349601723523,2354569664936), powerIntervalFromScaled (110923279694308163/250000000000000000:ℚ) (3045755599549,3051040620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527)⟩,⟨powerIntervalFromScaled (347012669421462461/500000000000000000:ℚ) (5860544637261,5865113205791), powerIntervalFromScaled (193764045809733163/250000000000000000:ℚ) (6888085811530,6891831539382)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192)⟩,⟨powerIntervalFromScaled (434814813656563117/1000000000000000000:ℚ) (2957008910849,2962267679139), powerIntervalFromScaled (4049604848656221/8000000000000000:ℚ) (3693473639418,3698842358704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20893534644810,20964931812910), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21272233307665,21346699708035)⟩,⟨powerIntervalFromScaled (382805039502363117/1000000000000000000:ℚ) (2454210117068,2459243016001), powerIntervalFromScaled (3649746686930621/8000000000000000:ℚ) (3172359055974,3177675025606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735)⟩,⟨powerIntervalFromScaled (711403976827863117/1000000000000000000:ℚ) (6076473488292,6080889517275), powerIntervalFromScaled (6350983381090621/8000000000000000:ℚ) (7134103575410,7137617793042)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787)⟩,⟨powerIntervalFromScaled (228433543089969049/500000000000000000:ℚ) (3178960871876,3184278250555), powerIntervalFromScaled (497870837014021829/1000000000000000000:ℚ) (3604897598024,3610265364558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21272233307665,21346699708035), powerIntervalFromScaled (585558551567/411159552000:ℚ) (21462953186718,21538977260391)⟩,⟨powerIntervalFromScaled (203645679524519049/500000000000000000:ℚ) (2687235636396,2692390228612), powerIntervalFromScaled (449133686474421829/1000000000000000000:ℚ) (3100547730311,3105847069480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24842343232191,24947219777183)⟩,⟨powerIntervalFromScaled (371050704040469049/500000000000000000:ℚ) (6463868916916,6467983500709), powerIntervalFromScaled (789957938153621829/1000000000000000000:ℚ) (7082692663654,7086256296590)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960)⟩,⟨powerIntervalFromScaled (92230840147772221/200000000000000000:ℚ) (3222696411448,3228022621633), powerIntervalFromScaled (502528207523729757/1000000000000000000:ℚ) (3654338707555,3659707392340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (585558551567/411159552000:ℚ) (21462953186718,21538977260391), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21654587570808,21732184754083)⟩,⟨powerIntervalFromScaled (82563075397292221/200000000000000000:ℚ) (2740722487639,2745900754935), powerIntervalFromScaled (455049663336029757/1000000000000000000:ℚ) (3160477370628,3165790753794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24842343232191,24947219777183), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680)⟩,⟨powerIntervalFromScaled (150150876306752221/200000000000000000:ℚ) (6574428446456,6578450703184), powerIntervalFromScaled (799059531295729757/1000000000000000000:ℚ) (7202394150792,7205841894629)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559)⟩,⟨powerIntervalFromScaled (465354795991735889/1000000000000000000:ℚ) (3265732289830,3271066345079), powerIntervalFromScaled (101419804788719511/200000000000000000:ℚ) (3703067698399,3708436333600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21654587570808,21732184754083), powerIntervalFromScaled (590387947441/411159552000:ℚ) (21847137062287,21926322839925)⟩,⟨powerIntervalFromScaled (418266146487235889/1000000000000000000:ℚ) (2793825922273,2799026188217), powerIntervalFromScaled (92178517396039511/200000000000000000:ℚ) (3220022111614,3225347806750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027)⟩,⟨powerIntervalFromScaled (759349720639035889/1000000000000000000:ℚ) (6684837219557,6688764571442), powerIntervalFromScaled (161620806838079511/200000000000000000:ℚ) (7321971771912,7325300852578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850)⟩,⟨powerIntervalFromScaled (469468645720796977/1000000000000000000:ℚ) (3308054131114,3313395094459), powerIntervalFromScaled (15986970032257297/31250000000000000:ℚ) (3751069341648,3756437013644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (590387947441/411159552000:ℚ) (21847137062287,21926322839925), powerIntervalFromScaled (296401322689/205579776000:ℚ) (22040602261428,22121392166514)⟩,⟨powerIntervalFromScaled (423643454477696977/1000000000000000000:ℚ) (2846528571584,2851749214059), powerIntervalFromScaled (14583194571832297/31250000000000000:ℚ) (3279163974194,3284500308031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404)⟩,⟨powerIntervalFromScaled (767887223009996977/1000000000000000000:ℚ) (6795077352738,6798907293685), powerIntervalFromScaled (25534100852738547/31250000000000000:ℚ) (7441407035538,7444614754195)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22667567470439,22753610014524)⟩,⟨powerIntervalFromScaled (473495525916312689/1000000000000000000:ℚ) (3349647892113,3354994875169), powerIntervalFromScaled (257990007969267951/500000000000000000:ℚ) (3798328734748,3803694583248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (22040602261428,22121392166514), powerIntervalFromScaled (39681156221/27410636800:ℚ) (22234983766449,22317393380251)⟩,⟨powerIntervalFromScaled (428947090032812689/1000000000000000000:ℚ) (2898813436696,2904052887383), powerIntervalFromScaled (236179176255617951/500000000000000000:ℚ) (3337885336463,3343230693969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25741094508254,25854018788385)⟩,⟨powerIntervalFromScaled (776366688371012689/1000000000000000000:ℚ) (6905131216338,6908861311553), powerIntervalFromScaled (413010446662317951/500000000000000000:ℚ) (7560681700057,7563765432733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22667567470439,22753610014524), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710)⟩,⟨powerIntervalFromScaled (119358803683401307/250000000000000000:ℚ) (3390499856775,3395852018841), powerIntervalFromScaled (104057941631103463/200000000000000000:ℚ) (3844831296149,3850194513303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39681156221/27410636800:ℚ) (22234983766449,22317393380251), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22430282173523,22514327125353)⟩,⟨powerIntervalFromScaled (108544211083651307/250000000000000000:ℚ) (2950663878169,2955920622016), powerIntervalFromScaled (95596147823963463/200000000000000000:ℚ) (3396168924069,3401521747908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25741094508254,25854018788385), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959)⟩,⟨powerIntervalFromScaled (196196979628776307/250000000000000000:ℚ) (7014981428341,7018609313944), powerIntervalFromScaled (166978563456083463/200000000000000000:ℚ) (7679777767802,7682734965023)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23032880649195,23122021219986)⟩,⟨powerIntervalFromScaled (481287492452136767/1000000000000000000:ℚ) (3430596630922,3435953178070), powerIntervalFromScaled (26225593973741549/50000000000000000:ℚ) (3890562760253,3895922589742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22430282173523,22514327125353), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22626498076794,22712194043874)⟩,⟨powerIntervalFromScaled (439332510630636767/1000000000000000000:ℚ) (3002063606216,3007336180886), powerIntervalFromScaled (24176458093181549/50000000000000000:ℚ) (3453997801154,3459356591134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551)⟩,⟨powerIntervalFromScaled (793150717263336767/1000000000000000000:ℚ) (7124610848493,7128134231122), powerIntervalFromScaled (42185339316566549/50000000000000000:ℚ) (7798677479401,7801505665809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23032880649195,23122021219986), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389)⟩,⟨powerIntervalFromScaled (9701042828677443/20000000000000000:ℚ) (3469925137268,3475285321422), powerIntervalFromScaled (264323146971162449/500000000000000000:ℚ) (3935509172623,3940864908748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22626498076794,22712194043874), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22823632068395,22910994775715)⟩,⟨powerIntervalFromScaled (8888277683875443/20000000000000000:ℚ) (3052996671474,3058283666782), powerIntervalFromScaled (244501699337462449/500000000000000000:ℚ) (3511355361793,3516718674293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036)⟩,⟨powerIntervalFromScaled (16029097808503443/20000000000000000:ℚ) (7234002572683,7237419229090), powerIntervalFromScaled (426231294903512449/500000000000000000:ℚ) (7917363308356,7920060082327)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23401332225520,23493624840422)⟩,⟨powerIntervalFromScaled (48872894608430759/100000000000000000:ℚ) (3508472610737,3513835728738), powerIntervalFromScaled (266346358907493731/500000000000000000:ℚ) (3979656885466,3985007872221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22823632068395,22910994775715), powerIntervalFromScaled (604876135063/411159552000:ℚ) (23021684738459,23110729958647)⟩,⟨powerIntervalFromScaled (44942076228360759/100000000000000000:ℚ) (3103447456332,3108747513667), powerIntervalFromScaled (247201614818743731/500000000000000000:ℚ) (3568225321926,3573591769317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766)⟩,⟨powerIntervalFromScaled (80970024575910759/100000000000000000:ℚ) (7343139927553,7346447704203), powerIntervalFromScaled (430580009574693731/500000000000000000:ℚ) (8035817955886,8038380989138)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23401332225520,23493624840422), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071)⟩,⟨powerIntervalFromScaled (492317692814201519/1000000000000000000:ℚ) (3546226594036,3551591986706), powerIntervalFromScaled (536650919520246313/1000000000000000000:ℚ) (4022992553369,4028338183511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (23021684738459,23110729958647), powerIntervalFromScaled (607290833/411159552:ℚ) (23220656675135,23311400228320)⟩,⟨powerIntervalFromScaled (454352944108101519/1000000000000000000:ℚ) (3153400666730,3158712478459), powerIntervalFromScaled (499728436945146313/1000000000000000000:ℚ) (3624591711724,3629959961777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579)⟩,⟨powerIntervalFromScaled (817886592935801519/1000000000000000000:ℚ) (7452006465371,7455203278026), powerIntervalFromScaled (869798867871046313/1000000000000000000:ℚ) (8154024345968,8156451383166)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23772925891011,23868424865809)⟩,⟨powerIntervalFromScaled (495818170002096973/1000000000000000000:ℚ) (3583174933491,3588541984681), powerIntervalFromScaled (16891270925450571/31250000000000000:ℚ) (4065503129258,4070842843361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23220656675135,23311400228320), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23420548464606,23513006218283)⟩,⟨powerIntervalFromScaled (459210230787396973/1000000000000000000:ℚ) (3202841324438,3208163633304), powerIntervalFromScaled (15780587651931821/31250000000000000:ℚ) (3680438868375,3685807643651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825)⟩,⟨powerIntervalFromScaled (826013743501496973/1000000000000000000:ℚ) (7560585959118,7563669792421), powerIntervalFromScaled (27449341609875571/31250000000000000:ℚ) (8271965620607,8274254478962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23772925891011,23868424865809), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609)⟩,⟨powerIntervalFromScaled (499230167958343977/1000000000000000000:ℚ) (3619305775114,3624673910747), powerIntervalFromScaled (272150870372044557/500000000000000000:ℚ) (4107175860590,4112509146093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23420548464606,23513006218283), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23621360691097,23715548559997)⟩,⟨powerIntervalFromScaled (463992425317843977/1000000000000000000:ℚ) (3251754759755,3257086358258), powerIntervalFromScaled (255077059841444557/500000000000000000:ℚ) (3735751429262,3741119506497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380)⟩,⟨powerIntervalFromScaled (834081510842243977/1000000000000000000:ℚ) (7668862397770,7671831304826), powerIntervalFromScaled (443450003810594557/500000000000000000:ℚ) (8389625135293,8391773704156)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24147665314633,24246425261954)⟩,⟨powerIntervalFromScaled (125638369722362943/250000000000000000:ℚ) (3654607560906,3659976248005), powerIntervalFromScaled (53515030039787/97656250000000:ℚ) (4147998285753,4153324676004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23621360691097,23715548559997), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23823093936895,23919027882850)⟩,⟨powerIntervalFromScaled (117174833134262943/250000000000000000:ℚ) (3300126604611,3305466334380), powerIntervalFromScaled (100635580018949/195312500000000:ℚ) (3790514325497,3795880534972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666)⟩,⟨powerIntervalFromScaled (210522427537412943/250000000000000000:ℚ) (7776819981803,7779672083750), powerIntervalFromScaled (699501480998921/781250000000000:ℚ) (8506986454653,8508992695107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24147665314633,24246425261954), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846)⟩,⟨powerIntervalFromScaled (252893948432196059/500000000000000000:ℚ) (3689069025370,3694437771091), powerIntervalFromScaled (275798473458632131/500000000000000000:ℚ) (4187958230675,4193277303957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23823093936895,23919027882850), powerIntervalFromScaled (51412468729/34263296000:ℚ) (24025748782360,24123444814174)⟩,⟨powerIntervalFromScaled (236665379545296059/500000000000000000:ℚ) (3347942786054,3353289537208), powerIntervalFromScaled (260139372575032131/500000000000000000:ℚ) (3844712775807,3850076000714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669)⟩,⟨powerIntervalFromScaled (425019079193796059/500000000000000000:ℚ) (7884443118874,7887176604456), powerIntervalFromScaled (451882198549782131/500000000000000000:ℚ) (8624033348285,8625895292728)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24525554143023,24627629970815)⟩,⟨powerIntervalFromScaled (508933217780904749/1000000000000000000:ℚ) (3722679192240,3728047542883), powerIntervalFromScaled (277555318682263263/500000000000000000:ℚ) (4227043805614,4232355184172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (24025748782360,24123444814174), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24229325805938,24328799979258)⟩,⟨powerIntervalFromScaled (477886513398704749/1000000000000000000:ℚ) (3395189520078,3400542230574), powerIntervalFromScaled (262613819104413263/500000000000000000:ℚ) (3898332280734,3903691456523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953)⟩,⟨powerIntervalFromScaled (857926674259204749/1000000000000000000:ℚ) (7991716419678,7994329544808), powerIntervalFromScaled (456053657589163263/500000000000000000:ℚ) (8740749786749,8742465538473)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24525554143023,24627629970815), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932)⟩,⟨powerIntervalFromScaled (25599461966630249/50000000000000000:ℚ) (3755427371392,3760794911411), powerIntervalFromScaled (55853475958359097/100000000000000000:ℚ) (4265243402150,4270546751203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24229325805938,24328799979258), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24433825584179,24535094001361)⟩,⟨powerIntervalFromScaled (24118320281205249/50000000000000000:ℚ) (3441853305785,3447210960765), powerIntervalFromScaled (53010064292649097/100000000000000000:ℚ) (3951358617134,3956712730861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684)⟩,⟨powerIntervalFromScaled (43287753908760249/50000000000000000:ℚ) (8098624693980,8101115781303), powerIntervalFromScaled (92039045505879097/100000000000000000:ℚ) (8857119937736,8858687670510)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24906596000783,25012042910815)⟩,⟨powerIntervalFromScaled (128738940244554751/250000000000000000:ℚ) (3787303155965,3792669506969), powerIntervalFromScaled (280934548058533191/500000000000000000:ℚ) (4302545690329,4307840717081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24433825584179,24535094001361), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24639248691747,24742327501731)⟩,⟨powerIntervalFromScaled (121692561910354751/250000000000000000:ℚ) (3487920919868,3493282550985), powerIntervalFromScaled (267448777604333191/500000000000000000:ℚ) (4003777832965,4009125922623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640)⟩,⟨powerIntervalFromScaled (218380798055754751/250000000000000000:ℚ) (8205152946803,8207520385256), powerIntervalFromScaled (464306811849783191/500000000000000000:ℚ) (8973128162370,8974546120006)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24906596000783,25012042910815), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640)⟩,⟨powerIntervalFromScaled (51783258391043411/100000000000000000:ℚ) (3818296419646,3823661239394), powerIntervalFromScaled (565113431383392647/1000000000000000000:ℚ) (4338939616005,4344226068642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24639248691747,24742327501731), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24845595701433,24950501099617)⟩,⟨powerIntervalFromScaled (49109785300683411/100000000000000000:ℚ) (3533379411378,3538744096121), powerIntervalFromScaled (539618172781092647/1000000000000000000:ℚ) (4055576242349,4060917396195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233)⟩,⟨powerIntervalFromScaled (88123084013713411/100000000000000000:ℚ) (8311286374782,8313528619148), powerIntervalFromScaled (936776629842692647/1000000000000000000:ℚ) (9088759011681,9090025507607)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25290794490770,25399667977149)⟩,⟨powerIntervalFromScaled (20824780441015913/40000000000000000:ℚ) (3848397314128,3853760295513), powerIntervalFromScaled (28413377582173587/50000000000000000:ℚ) (4374414398313,4379692064998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24845595701433,24950501099617), powerIntervalFromScaled (629023114433/411159552000:ℚ) (25052867184171,25159615412279)⟩,⟨powerIntervalFromScaled (19813961477103913/40000000000000000:ℚ) (3578216096753,3583582957763), powerIntervalFromScaled (27213114757823587/50000000000000000:ℚ) (4106740420860,4112073776735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523)⟩,⟨powerIntervalFromScaled (35555113890763913/40000000000000000:ℚ) (8417010362638,8419125933097), powerIntervalFromScaled (47243964199043587/50000000000000000:ℚ) (9203997223189,9205110640013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25290794490770,25399667977149), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662)⟩,⟨powerIntervalFromScaled (65414543361802939/125000000000000000:ℚ) (3877596266746,3882957136779), powerIntervalFromScaled (571331244969503023/1000000000000000000:ℚ) (4408959527321,4414228235177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (25052867184171,25159615412279), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25261063709050,25369671055011)⟩,⟨powerIntervalFromScaled (62440452029315439/125000000000000000:ℚ) (3622418555137,3627786759512), powerIntervalFromScaled (548829723604403023/1000000000000000000:ℚ) (4157257201082,4162581945719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238)⟩,⟨powerIntervalFromScaled (112058005069940439/125000000000000000:ℚ) (8522310479816,8524297961492), powerIntervalFromScaled (952921398327103023/1000000000000000000:ℚ) (9318827717640,9319786506712)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662), powerIntervalFromScaled (12724866757/8223191040:ℚ) (25678153194382,25790509042085)⟩,⟨powerIntervalFromScaled (65740362216849227/125000000000000000:ℚ) (3905883978261,3911242497038), powerIntervalFromScaled (574304301213756849/1000000000000000000:ℚ) (4442564761818,4447824375905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25261063709050,25369671055011), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25470185843326,25580668641146)⟩,⟨powerIntervalFromScaled (62952676169149227/125000000000000000:ℚ) (3665974623914,3671343382509), powerIntervalFromScaled (553320261119856849/1000000000000000000:ℚ) (4207113668365,4212429036692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785)⟩,⟨powerIntervalFromScaled (112998656063774227/125000000000000000:ℚ) (8627172477236,8629030519743), powerIntervalFromScaled (960902786783756849/1000000000000000000:ℚ) (9433235595847,9434038276820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (25678153194382,25790509042085), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916)⟩,⟨powerIntervalFromScaled (105687794276491129/200000000000000000:ℚ) (3933251420806,3938607380476), powerIntervalFromScaled (577186511978839701/1000000000000000000:ℚ) (4475220127245,4480470549533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25470185843326,25580668641146), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25680234152437,25792608782074)⟩,⟨powerIntervalFromScaled (101528447255371129/200000000000000000:ℚ) (3708872394490,3714240961211), powerIntervalFromScaled (557733712394639701/1000000000000000000:ℚ) (4256297156811,4261602431249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274)⟩,⟨powerIntervalFromScaled (182290660231391129/200000000000000000:ℚ) (8731582284177,8733309601164), powerIntervalFromScaled (968823264914639701/1000000000000000000:ℚ) (9547206135686,9547851296068)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916), powerIntervalFromScaled (320352457051/205579776000:ℚ) (26068675671833,26184569955260)⟩,⟨powerIntervalFromScaled (530864377264540689/1000000000000000000:ℚ) (3959689835967,3965043059690), powerIntervalFromScaled (579977670587957179/1000000000000000000:ℚ) (4506915913773,4512157082103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25680234152437,25792608782074), powerIntervalFromScaled (12523174631/8061952000:ℚ) (25891209200014,26005492087256)⟩,⟨powerIntervalFromScaled (511585918539840689/1000000000000000000:ℚ) (3751100208287,3756467879373), powerIntervalFromScaled (562069883787557179/1000000000000000000:ℚ) (4304795245452,4310089755202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524)⟩,⟨powerIntervalFromScaled (918856030043140689/1000000000000000000:ℚ) (8835526005276,8837121373962), powerIntervalFromScaled (976682649914357179/1000000000000000000:ℚ) (9660724789151,9661211083857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (320352457051/205579776000:ℚ) (26068675671833,26184569955260), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26265124432591,26382809051832)⟩,⟨powerIntervalFromScaled (533198926373388091/1000000000000000000:ℚ) (3985190733024,3990541073922), powerIntervalFromScaled (291338786028285337/500000000000000000:ℚ) (4537642674499,4542874561544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (25891209200014,26005492087256), powerIntervalFromScaled (320548302059/205579776000:ℚ) (26103111547892,26219319164235)⟩,⟨powerIntervalFromScaled (515452279191488091/1000000000000000000:ℚ) (3792646652944,3798012766249), powerIntervalFromScaled (283164291648435337/500000000000000000:ℚ) (4352595754620,4357878874947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090)⟩,⟨powerIntervalFromScaled (926197268194288091/1000000000000000000:ℚ) (8938989917645,8940452178357), powerIntervalFromScaled (492240380291185337/500000000000000000:ℚ) (9773777179575,9774103330480)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26265124432591,26382809051832), powerIntervalFromScaled (322583245177/205579776000:ℚ) (26462365462430,26581854543970)⟩,⟨powerIntervalFromScaled (535442431240530963/1000000000000000000:ℚ) (4009745887316,4015093227419), powerIntervalFromScaled (146321503266094357/250000000000000000:ℚ) (4567391223788,4572613835998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (26103111547892,26219319164235), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26315941756127,26434090618652)⟩,⟨powerIntervalFromScaled (519241142770630963/1000000000000000000:ℚ) (3833500558717,3838864492976), powerIntervalFromScaled (142627405133144357/250000000000000000:ℚ) (4399686742499,4404957894006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270)⟩,⟨powerIntervalFromScaled (933476850092530963/1000000000000000000:ℚ) (9041960468089,9043288523796), powerIntervalFromScaled (248054354323594357/250000000000000000:ℚ) (9886349098909,9886513894391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (322583245177/205579776000:ℚ) (26462365462430,26581854543970), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641)⟩,⟨powerIntervalFromScaled (268797352955942527/500000000000000000:ℚ) (4033347338748,4038691587931), powerIntervalFromScaled (7347534899102117/12500000000000000:ℚ) (4596152635723,4601366012271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26315941756127,26434090618652), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26529700383006,26649807054256)⟩,⟨powerIntervalFromScaled (261476167640792527/500000000000000000:ℚ) (3873650995062,3879012169162), powerIntervalFromScaled (7182660083620867/12500000000000000:ℚ) (4446056501850,4451315149749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125)⟩,⟨powerIntervalFromScaled (470347305826442527/500000000000000000:ℚ) (9144424270441,9145617086285), powerIntervalFromScaled (12498655524707117/12500000000000000:ℚ) (9998426505130,9998428799614)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27058846551964,27183834136658)⟩,⟨powerIntervalFromScaled (52174213984478831/100000000000000000:ℚ) (3860543659401,3865905801596), powerIntervalFromScaled (152593615223947973/250000000000000000:ℚ) (4856634340403,4861752319517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26529700383006,26649807054256), powerIntervalFromScaled (325377697933/205579776000:ℚ) (26960005117065,27084077274650)⟩,⟨powerIntervalFromScaled (50867225809158831/100000000000000000:ℚ) (3719886969780,3725255370155), powerIntervalFromScaled (150099693673747973/250000000000000000:ℚ) (4740952775211,4746115701855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006)⟩,⟨powerIntervalFromScaled (92993696412058831/100000000000000000:ℚ) (8991841744747,8993235336427), powerIntervalFromScaled (258217696732647973/250000000000000000:ℚ) (10483801820546,10484525237161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27058846551964,27183834136658), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556)⟩,⟨powerIntervalFromScaled (525246386658406231/1000000000000000000:ℚ) (3898535860008,3903895018366), powerIntervalFromScaled (123021923913004949/200000000000000000:ℚ) (4911852896062,4916947998030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (26960005117065,27084077274650), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27394030181435,27522134618094)⟩,⟨powerIntervalFromScaled (515362243168506231/1000000000000000000:ℚ) (3791677514119,3797043671350), powerIntervalFromScaled (121680725983764949/200000000000000000:ℚ) (4833709999892,4838837208350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041)⟩,⟨powerIntervalFromScaled (943719429690506231/1000000000000000000:ℚ) (9187473288562,9188608784973), powerIntervalFromScaled (209626604642704949/200000000000000000:ℚ) (10710873389811,10711947696126)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27865272938003,27997791791634)⟩,⟨powerIntervalFromScaled (8255967325376223/15625000000000000:ℚ) (3932630078987,3937986099846), powerIntervalFromScaled (309737577466533809/500000000000000000:ℚ) (4962935811256,4968008943473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27394030181435,27522134618094), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27831779979943,27963983847836)⟩,⟨powerIntervalFromScaled (8152155147844973/15625000000000000:ℚ) (3860498082305,3865860227753), powerIntervalFromScaled (308047180276633809/500000000000000000:ℚ) (4923361139649,4928451359444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699)⟩,⟨powerIntervalFromScaled (14957049322651223/15625000000000000:ℚ) (9380837093499,9381711523863), powerIntervalFromScaled (531573111819783809/500000000000000000:ℚ) (10935731533867,10937160249381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27865272938003,27997791791634), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (265573646900037231/500000000000000000:ℚ) (3962777448649,3968130336035), powerIntervalFromScaled (623469520779802483/1000000000000000000:ℚ) (5009821784025,5014874076743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27831779979943,27963983847836), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (263898998997037231/500000000000000000:ℚ) (3926273786305,3931630424897), powerIntervalFromScaled (623469520779802483/1000000000000000000:ℚ) (5009821784025,5014874076743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (485265451951337231/500000000000000000:ℚ) (9571834651284,9572445511023), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T13Pack4Fast.wy smallRowParametersB6T13Pack4Fast.wz smallRowParametersB6T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7121636273129/8000000000000:ℚ),(3201116273129/8000000000000:ℚ),(122673/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (44982853/535364000:ℚ) (46338641413,47500624390)⟩,⟨powerIntervalFromScaled (2316932070537231/500000000000000000:ℚ) (3849120342,3893508520), powerIntervalFromScaled (124620790270979511/200000000000000000:ℚ) (5005524923169,5010579152435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (3978399/2141456000:ℚ) (11850268,12619388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113013914307559511/200000000000000000:ℚ) (4338446963603,4343733535286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (12240313/401523000:ℚ) (5134026995,5316396056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113013914307559511/200000000000000000:ℚ) (4338446963603,4343733535286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (46338641413,47500624390), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (99718293720212221/200000000000000000:ℚ) (3612533640223,3617901612810), powerIntervalFromScaled (176371062331595673/200000000000000000:ℚ) (8319904161721,8322136153623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (11850268,12619388), powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348)⟩,⟨powerIntervalFromScaled (95801050515972221/200000000000000000:ℚ) (3406823722342,3412177752633), powerIntervalFromScaled (175420812838435673/200000000000000000:ℚ) (8254407454241,8256717039608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5134026995,5316396056), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (90583788304352221/200000000000000000:ℚ) (3138851052166,3144159560208), powerIntervalFromScaled (175318369303895673/200000000000000000:ℚ) (8247356239350,8249674133210)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (257351689/1070728000:ℚ) (453356516732,459866087706)⟩,⟨powerIntervalFromScaled (829375685670588151/1000000000000000000:ℚ) (7605646918288,7608683195798), powerIntervalFromScaled (114654458490859323/125000000000000000:ℚ) (8812740798317,8814365244161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348), powerIntervalFromScaled (7463809213/25697472000:ℚ) (683694644412,692199811472)⟩,⟨powerIntervalFromScaled (806142313293988151/1000000000000000000:ℚ) (7295982919371,7299338033739), powerIntervalFromScaled (112233518648209323/125000000000000000:ℚ) (8541845591754,8543809101501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1055900582963,1066896923247)⟩,⟨powerIntervalFromScaled (768672602116488151/1000000000000000000:ℚ) (6805247153127,6809067975848), powerIntervalFromScaled (109001211877259323/125000000000000000:ℚ) (8184363021799,8186754750460)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (453356516732,459866087706), powerIntervalFromScaled (584166857/2141456000:ℚ) (596686531151,604488380376)⟩,⟨powerIntervalFromScaled (878136457502409201/1000000000000000000:ℚ) (8268625227418,8270918033215), powerIntervalFromScaled (922666690585864319/1000000000000000000:ℚ) (8889184062733,8890710618440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (683694644412,692199811472), powerIntervalFromScaled (16410832111/51394944000:ℚ) (839723187308,849364379151)⟩,⟨powerIntervalFromScaled (853648857624909201/1000000000000000000:ℚ) (7933486876766,7936165597420), powerIntervalFromScaled (899632877817864319/1000000000000000000:ℚ) (8566418009523,8568351273575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1055900582963,1066896923247), powerIntervalFromScaled (497627963/1284873600:ℚ) (1276604245168,1288771253943)⟩,⟨powerIntervalFromScaled (809708170145709201/1000000000000000000:ℚ) (7343245065018,7346552735634), powerIntervalFromScaled (862412283962764319/1000000000000000000:ℚ) (8052918970020,8055462484447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (584166857/2141456000:ℚ) (596686531151,604488380376), powerIntervalFromScaled (5106487/16730125:ℚ) (761433547528,770523301416)⟩,⟨powerIntervalFromScaled (444752534512799379/500000000000000000:ℚ) (8425700790287,8427805861886), powerIntervalFromScaled (186759011764491719/200000000000000000:ℚ) (9046470075543,9047792214548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (839723187308,849364379151), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722)⟩,⟨powerIntervalFromScaled (432083127247499379/500000000000000000:ℚ) (8076890643681,8079406708200), powerIntervalFromScaled (181898278641351719/200000000000000000:ℚ) (8704099928488,8705861831775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1276604245168,1288771253943), powerIntervalFromScaled (674132563/1606092000:ℚ) (1520041706753,1533295126769)⟩,⟨powerIntervalFromScaled (406613943245149379/500000000000000000:ℚ) (7389990255783,7393250565666), powerIntervalFromScaled (173160657484151719/200000000000000000:ℚ) (8099284453233,8101774781018)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (761433547528,770523301416), powerIntervalFromScaled (1376724151/4282912000:ℚ) (851969175937,861693475439)⟩,⟨powerIntervalFromScaled (905971356074882913/1000000000000000000:ℚ) (8654860124305,8656683679107), powerIntervalFromScaled (929161533177050771/1000000000000000000:ℚ) (8980874747005,8982282625114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722), powerIntervalFromScaled (37271305277/102789888000:ℚ) (1106497749071,1117779891911)⟩,⟨powerIntervalFromScaled (880362714427682913/1000000000000000000:ℚ) (8299310825462,8301567295364), powerIntervalFromScaled (903988364351450771/1000000000000000000:ℚ) (8627160132873,8629018190727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1520041706753,1533295126769), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1650384300998,1664143153241)⟩,⟨powerIntervalFromScaled (825726388294682913/1000000000000000000:ℚ) (7556738397285,7559826273078), powerIntervalFromScaled (853300717254550771/1000000000000000000:ℚ) (7928753930668,7931437955684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (1376724151/4282912000:ℚ) (851969175937,861693475439), powerIntervalFromScaled (144618763/428291200:ℚ) (948011304696,958359961184)⟩,⟨powerIntervalFromScaled (454104992716112257/500000000000000000:ℚ) (8686164809557,8687949215904), powerIntervalFromScaled (931361780256179593/1000000000000000000:ℚ) (9012004099918,9013371375795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37271305277/102789888000:ℚ) (1106497749071,1117779891911), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860)⟩,⟨powerIntervalFromScaled (441218811182312257/500000000000000000:ℚ) (8327942670040,8330165086917), powerIntervalFromScaled (905908922942779593/1000000000000000000:ℚ) (8653987580754,8655812224366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1650384300998,1664143153241), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1786526229052,1800762167916)⟩,⟨powerIntervalFromScaled (411984882379512257/500000000000000000:ℚ) (7533231449004,7536343960629), powerIntervalFromScaled (851520267750079593/1000000000000000000:ℚ) (7904562813227,7907273885665)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (948011304696,958359961184), powerIntervalFromScaled (1515651109/4282912000:ℚ) (1049606221572,1060566232457)⟩,⟨powerIntervalFromScaled (454654505366690517/500000000000000000:ℚ) (8701546512658,8703311622986), powerIntervalFromScaled (932428434312854017/1000000000000000000:ℚ) (9027107508984,9028455028923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1306538898217,1318850331912)⟩,⟨powerIntervalFromScaled (441740300393940517/500000000000000000:ℚ) (8342346604803,8344551836251), powerIntervalFromScaled (906801655061754017/1000000000000000000:ℚ) (8666466738141,8668275797356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1786526229052,1800762167916), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1928503621735,1943186003951)⟩,⟨powerIntervalFromScaled (410523516791990517/500000000000000000:ℚ) (7494171176602,7497324387840), powerIntervalFromScaled (848576941877254017/1000000000000000000:ℚ) (7864622938428,7867378430371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515651109/4282912000:ℚ) (1049606221572,1060566232457), powerIntervalFromScaled (396278647/1070728000:ℚ) (1156798403074,1168354041826)⟩,⟨powerIntervalFromScaled (909268408223876577/1000000000000000000:ℚ) (8700978096166,8702743920265), powerIntervalFromScaled (116545182488452113/125000000000000000:ℚ) (9026158941831,9027507703622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1306538898217,1318850331912), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665)⟩,⟨powerIntervalFromScaled (883493110639976577/1000000000000000000:ℚ) (8342519418493,8344724443535), powerIntervalFromScaled (113333524030389613/125000000000000000:ℚ) (8664600751210,8666412142398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1928503621735,1943186003951), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2076351549351,2091447489639)⟩,⟨powerIntervalFromScaled (816959063442576577/1000000000000000000:ℚ) (7439646218435,7442855746708), powerIntervalFromScaled (105558964986414613/125000000000000000:ℚ) (7809023601158,7811840436149)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1156798403074,1168354041826), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1269630663764,1281763563248)⟩,⟨powerIntervalFromScaled (454044236886421109/500000000000000000:ℚ) (8684464689366,8686251226044), powerIntervalFromScaled (93116118814103707/100000000000000000:ℚ) (9009164687322,9010535673164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1524607758724,1537879733797)⟩,⟨powerIntervalFromScaled (441238428358971109/500000000000000000:ℚ) (8328484369011,8330706140240), powerIntervalFromScaled (90551044411313707/100000000000000000:ℚ) (8648419236347,8650250825443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2076351549351,2091447489639), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2230104087991,2245578511566)⟩,⟨powerIntervalFromScaled (405853489470521109/500000000000000000:ℚ) (7369779635994,7373060475651), powerIntervalFromScaled (83920587351333707/100000000000000000:ℚ) (7737888310963,7740782788463)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1269630663764,1281763563248), powerIntervalFromScaled (862020773/2141456000:ℚ) (1388144287346,1400833517243)⟩,⟨powerIntervalFromScaled (905769824842372819/1000000000000000000:ℚ) (8652043694611,8653870763455), powerIntervalFromScaled (92882831907956269/100000000000000000:ℚ) (8976163367807,8977577377323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1524607758724,1537879733797), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023)⟩,⟨powerIntervalFromScaled (880433796864372819/1000000000000000000:ℚ) (8300291182214,8302546488514), powerIntervalFromScaled (90333060958356269/100000000000000000:ℚ) (8617978304059,8619847770215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2230104087991,2245578511566), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2389794379643,2405610071847)⟩,⟨powerIntervalFromScaled (805292169381972819/1000000000000000000:ℚ) (7284729310403,7288095655984), powerIntervalFromScaled (83278097665686269/100000000000000000:ℚ) (7651375179510,7654362799389)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1388144287346,1400833517243), powerIntervalFromScaled (71740201/171316480:ℚ) (1512379142416,1525601281368)⟩,⟨powerIntervalFromScaled (180462681206907291/200000000000000000:ℚ) (8603784898041,8605671971277), powerIntervalFromScaled (462681964327048639/500000000000000000:ℚ) (8927226059046,8928703542410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1760923806710,1775073803959)⟩,⟨powerIntervalFromScaled (175473230755087291/200000000000000000:ℚ) (8258016130383,8260321460229), powerIntervalFromScaled (450065595653248639/500000000000000000:ℚ) (8573360664679,8575285364543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2389794379643,2405610071847), powerIntervalFromScaled (6851793563/12848736000:ℚ) (2555454686857,2571572340165)⟩,⟨powerIntervalFromScaled (159543260030967291/200000000000000000:ℚ) (7184688464983,7188153534417), powerIntervalFromScaled (412599459712198639/500000000000000000:ℚ) (7549677430662,7552772717721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (71740201/171316480:ℚ) (1512379142416,1525601281368), powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245)⟩,⟨powerIntervalFromScaled (56107531151578011/62500000000000000:ℚ) (8539790687281,8541756721708), powerIntervalFromScaled (920769480322630903/1000000000000000000:ℚ) (8862456521177,8864017412369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1760923806710,1775073803959), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531)⟩,⟨powerIntervalFromScaled (54579776862290511/62500000000000000:ℚ) (8201762193428,8204133598759), powerIntervalFromScaled (895915013893230903/1000000000000000000:ℚ) (8514675820385,8516672652987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6851793563/12848736000:ℚ) (2555454686857,2571572340165), powerIntervalFromScaled (882523/1606092:ℚ) (2727116442618,2743494701224)⟩,⟨powerIntervalFromScaled (49311332945459261/62500000000000000:ℚ) (7069886322882,7073462180628), powerIntervalFromScaled (816461925878530903/1000000000000000000:ℚ) (7433024042517,7436240371057)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1919790637543,1934447051301)⟩,⟨powerIntervalFromScaled (175557077845708469/200000000000000000:ℚ) (8263789564500,8266088081263), powerIntervalFromScaled (921777485728870461/1000000000000000000:ℚ) (8876653940674,8878196607774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363)⟩,⟨powerIntervalFromScaled (170939108144468469/200000000000000000:ℚ) (7947721848403,7950384590695), powerIntervalFromScaled (897415890294170461/1000000000000000000:ℚ) (8535551849537,8537523089574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2727116442618,2743494701224), powerIntervalFromScaled (3738482437/6424368000:ℚ) (3088566153889,3105333572322)⟩,⟨powerIntervalFromScaled (152139347425288469/200000000000000000:ℚ) (6702192573762,6706104764596), powerIntervalFromScaled (813303219988870461/1000000000000000000:ℚ) (7390991782142,7394251072587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1919790637543,1934447051301), powerIntervalFromScaled (107041121/214145600:ℚ) (2220680301457,2236132971341)⟩,⟨powerIntervalFromScaled (861763339985263691/1000000000000000000:ℚ) (8044055510427,8046609148077), powerIntervalFromScaled (11323555285058713/12500000000000000:ℚ) (8653645183026,8655470253866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854)⟩,⟨powerIntervalFromScaled (840498774533963691/1000000000000000000:ℚ) (7755334772696,7758210295625), powerIntervalFromScaled (11035716313839963/12500000000000000:ℚ) (8333737703651,8335953210794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3738482437/6424368000:ℚ) (3088566153889,3105333572322), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3474380028872,3491347625753)⟩,⟨powerIntervalFromScaled (736241874544063691/1000000000000000000:ℚ) (6389339104761,6393514375591), powerIntervalFromScaled (9862585889626213/12500000000000000:ℚ) (7070221189553,7073796728068)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2220680301457,2236132971341), powerIntervalFromScaled (151167271/267682000:ℚ) (2893941658621,2910525345189)⟩,⟨powerIntervalFromScaled (161261492165806097/200000000000000000:ℚ) (7298169664221,7301522593260), powerIntervalFromScaled (223312175194227149/250000000000000000:ℚ) (8477629393026,8479671458330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699)⟩,⟨powerIntervalFromScaled (158027735175606097/200000000000000000:ℚ) (7085063489047,7088624855114), powerIntervalFromScaled (218007196695827149/250000000000000000:ℚ) (8184625168978,8187016591834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3474380028872,3491347625753), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4319993791807,4336735389064)⟩,⟨powerIntervalFromScaled (132737291288306097/200000000000000000:ℚ) (5489570887262,5494374200514), powerIntervalFromScaled (191969682008852149/250000000000000000:ℚ) (6794967378423,6798797417851)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2893941658621,2910525345189), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (419147917069062769/500000000000000000:ℚ) (7725615659356,7728523436057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (411071353781112769/500000000000000000:ℚ) (7508806568484,7511944564752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4319993791807,4336735389064), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (347845310409762769/500000000000000000:ℚ) (5881128402208,5885682922987)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (926705237801511849/1000000000000000000:ℚ) (8946163087895,8947616055323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (926705237801511849/1000000000000000000:ℚ) (8946163087895,8947616055323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (748725419764111849/1000000000000000000:ℚ) (6548451062436,6552495257784)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (89889427/66920500:ℚ) (18914844675799,18970740075758)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (103759851358955673/200000000000000000:ℚ) (3828728734816,3834092956470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61255850493155673/200000000000000000:ℚ) (1770961214721,1775437557212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22570727118519,22655953002134)⟩,⟨powerIntervalFromScaled (30914506694874209/100000000000000000:ℚ) (1795255881615,1799757870993), powerIntervalFromScaled (177464109886475673/200000000000000000:ℚ) (8395445605519,8397587171766)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (18914844675799,18970740075758), powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295)⟩,⟨powerIntervalFromScaled (31600905178912221/200000000000000000:ℚ) (672485921874,675138402053), powerIntervalFromScaled (15658987611247139/20000000000000000:ℚ) (6990951943026,6994602402279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9994577901493139/20000000000000000:ℚ) (3624596572960,3629964823113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22570727118519,22655953002134), powerIntervalFromScaled (79676453/50190375:ℚ) (27135175289076,27260870952637)⟩,⟨powerIntervalFromScaled (104718554033312221/200000000000000000:ℚ) (3880593077485,3885953712638), powerIntervalFromScaled (23834406479931139/20000000000000000:ℚ) (12920452722714,12925288540519)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295), powerIntervalFromScaled (1646621269/1070728000:ℚ) (25335848399054,25445125504651)⟩,⟨powerIntervalFromScaled (460543347357301519/1000000000000000000:ℚ) (3216453167241,3221778169977), powerIntervalFromScaled (162554570690559511/200000000000000000:ℚ) (7383941701205,7387208163612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039)⟩,⟨powerIntervalFromScaled (179635196867501519/1000000000000000000:ℚ) (811338871132,814316091530), powerIntervalFromScaled (98101440058319511/200000000000000000:ℚ) (3527164043753,3532528361569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27135175289076,27260870952637), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29587340545513,29736303205445)⟩,⟨powerIntervalFromScaled (865701999169801519/1000000000000000000:ℚ) (8097898310146,8100390233617), powerIntervalFromScaled (248378124706439511/200000000000000000:ℚ) (13722705075915,13729048957437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (25335848399054,25445125504651), powerIntervalFromScaled (429021187/267682000:ℚ) (27701078293551,27832054776477)⟩,⟨powerIntervalFromScaled (56075782373753411/100000000000000000:ℚ) (4290102113057,4295399968639), powerIntervalFromScaled (29277614396288071/31250000000000000:ℚ) (9090278237336,9091542728949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852)⟩,⟨powerIntervalFromScaled (24125746176133411/100000000000000000:ℚ) (1249085637537,1252880567909), powerIntervalFromScaled (8954378783104973/15625000000000000:ℚ) (4428719122603,4433982528452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29587340545513,29736303205445), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32153781982766,32328113285537)⟩,⟨powerIntervalFromScaled (98590703838343411/100000000000000000:ℚ) (9794499493009,9794796082653), powerIntervalFromScaled (43327797237100571/31250000000000000:ℚ) (16118177652333,16129418594184)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27701078293551,27832054776477), powerIntervalFromScaled (140065319/85658240:ℚ) (28926292317535,29068885775706)⟩,⟨powerIntervalFromScaled (146146296259871129/200000000000000000:ℚ) (6319500225941,6323731214692), powerIntervalFromScaled (46759466574958587/50000000000000000:ℚ) (9066237890501,9067534055097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25106523341219,25213749928617)⟩,⟨powerIntervalFromScaled (74039017400411129/200000000000000000:ℚ) (2336845640246,2341805201681), powerIntervalFromScaled (27483787339513587/50000000000000000:ℚ) (4166635838927,4171958886018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32153781982766,32328113285537), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33480077918819,33667899879027)⟩,⟨powerIntervalFromScaled (235200370044171129/200000000000000000:ℚ) (12672260449895,12676644277247), powerIntervalFromScaled (69754537091563587/50000000000000000:ℚ) (16264455681295,16276013388019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (140065319/85658240:ℚ) (28926292317535,29068885775706), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30180027976097,30334759929480)⟩,⟨powerIntervalFromScaled (391993695711192527/500000000000000000:ℚ) (7004515421726,7008153154015), powerIntervalFromScaled (994996668009957179/1000000000000000000:ℚ) (9926887957230,9926994187925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25106523341219,25213749928617), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854)⟩,⟨powerIntervalFromScaled (201005246895392527/500000000000000000:ℚ) (2636416123982,2641546783170), powerIntervalFromScaled (587141997847357179/1000000000000000000:ℚ) (4588595639212,4593811467890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33480077918819,33667899879027), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34835206062049,35037065757963)⟩,⟨powerIntervalFromScaled (619682975775392527/500000000000000000:ℚ) (13681971051660,13688236673218), powerIntervalFromScaled (1465227250858257179/1000000000000000000:ℚ) (17472654864156,17486901014798)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30180027976097,30334759929480), powerIntervalFromScaled (3640559933/2141456000:ℚ) (31462375056348,31629774390461)⟩,⟨powerIntervalFromScaled (837364529071706231/1000000000000000000:ℚ) (7713062606251,7715983956628), powerIntervalFromScaled (263742121569022973/250000000000000000:ℚ) (10813067836679,10814302368971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713)⟩,⟨powerIntervalFromScaled (433329002291906231/1000000000000000000:ℚ) (2942238198648,2947492223430), powerIntervalFromScaled (156034830825322973/250000000000000000:ℚ) (5017697592151,5022746321385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34835206062049,35037065757963), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36219251282124,36435702815770)⟩,⟨powerIntervalFromScaled (1302882337666906231/1000000000000000000:ℚ) (14718274561919,14726584950929), powerIntervalFromScaled (383890332201747973/250000000000000000:ℚ) (18711326212070,18728455598024)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (31462375056348,31629774390461), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (445428752817287231/500000000000000000:ℚ) (8444449036041,8446531413535), powerIntervalFromScaled (557549225638883809/500000000000000000:ℚ) (11725099488665,11727825022957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (232071464441887231/500000000000000000:ℚ) (3253297950539,3258629824576), powerIntervalFromScaled (330329472789133809/500000000000000000:ℚ) (5452974747512,5457799276988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36219251282124,36435702815770), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (683272564106087231/500000000000000000:ℚ) (15780599843820,15791117207056), powerIntervalFromScaled (803043066274283809/500000000000000000:ℚ) (19979893960136,20000100618321)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (221487453/428291200:ℚ) (2390747178677,2406564755804)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85046753483119511/200000000000000000:ℚ) (2862174737692,2867401154235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (461763727/1070728000:ℚ) (1612082342736,1625697787190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2390747178677,2406564755804), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3347919433424,3364844316721)⟩,⟨powerIntervalFromScaled (37083125328512221/200000000000000000:ℚ) (849816562934,852877346185), powerIntervalFromScaled (9638770217303139/20000000000000000:ℚ) (3437387535297,3442744757211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577)⟩,⟨powerIntervalFromScaled (61644505091392221/200000000000000000:ℚ) (1787423695292,1791917469290), powerIntervalFromScaled (11642554194175139/20000000000000000:ℚ) (4531379501477,4536613305049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1612082342736,1625697787190), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2546297956460,2562400244073)⟩,⟨powerIntervalFromScaled (53132006781472221/200000000000000000:ℚ) (1438171196731,1442244094160), powerIntervalFromScaled (11196099889185139/20000000000000000:ℚ) (4279441803732,4284742040903)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3347919433424,3364844316721), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3892078944304,3909040810387)⟩,⟨powerIntervalFromScaled (32819325324974209/100000000000000000:ℚ) (1959366134524,1964029109414), powerIntervalFromScaled (469337471336659183/1000000000000000000:ℚ) (3306701995386,3312042750291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2551120812463,2567231212109)⟩,⟨powerIntervalFromScaled (46237421307754209/100000000000000000:ℚ) (3235177042217,3240505613320), powerIntervalFromScaled (591973134371259183/1000000000000000000:ℚ) (4643936317453,4649133770760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2546297956460,2562400244073), powerIntervalFromScaled (499341369/856582400:ℚ) (3100370741247,3117147446976)⟩,⟨powerIntervalFromScaled (40738258959084209/100000000000000000:ℚ) (2688116272844,2693271267351), powerIntervalFromScaled (549499619033059183/1000000000000000000:ℚ) (4164682813529,4170006216660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3892078944304,3909040810387), powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277)⟩,⟨powerIntervalFromScaled (176267833365928563/500000000000000000:ℚ) (2175578959159,2180423622902), powerIntervalFromScaled (97579470957715673/200000000000000000:ℚ) (3499742451775,3505104959672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2551120812463,2567231212109), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (249112905045228563/500000000000000000:ℚ) (3608658366972,3614026237932), powerIntervalFromScaled (124398633594535673/200000000000000000:ℚ) (4992476064691,4997536141959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3100370741247,3117147446976), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (214598909028328563/500000000000000000:ℚ) (2901292636342,2906532944500), powerIntervalFromScaled (113413635018855673/200000000000000000:ℚ) (4360914091547,4366195151444)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4791763562451,4808036459273)⟩,⟨powerIntervalFromScaled (394558648513888151/1000000000000000000:ℚ) (2565229241226,2570323965841), powerIntervalFromScaled (230893338137895103/500000000000000000:ℚ) (3229164681054,3234492123603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3276216460091,3293107393508)⟩,⟨powerIntervalFromScaled (546051555090388151/1000000000000000000:ℚ) (4126506746618,4131836840358), powerIntervalFromScaled (303743671080245103/500000000000000000:ℚ) (4823063605801,4828195046653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4042767079981,4059674942355)⟩,⟨powerIntervalFromScaled (469394800205688151/1000000000000000000:ℚ) (3307292915555,3312633761653), powerIntervalFromScaled (269243592742545103/500000000000000000:ℚ) (4043146955024,4048489861586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4791763562451,4808036459273), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5114155447998,5129983641022)⟩,⟨powerIntervalFromScaled (98799378320100783/250000000000000000:ℚ) (2571308065437,2576405970038), powerIntervalFromScaled (57620722931646823/125000000000000000:ℚ) (3220770278672,3226096118226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3276216460091,3293107393508), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007)⟩,⟨powerIntervalFromScaled (138131022245475783/250000000000000000:ℚ) (4198260407439,4203577503962), powerIntervalFromScaled (76565061711146823/125000000000000000:ℚ) (4881635596728,4886743330534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4042767079981,4059674942355), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4386994240499,4403683155066)⟩,⟨powerIntervalFromScaled (116956890469000783/250000000000000000:ℚ) (3291150565044,3296488864549), powerIntervalFromScaled (66983178962521823/125000000000000000:ℚ) (4014380971632,4019727720656)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5114155447998,5129983641022), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5279602580656,5295165857362)⟩,⟨powerIntervalFromScaled (409068709803809201/1000000000000000000:ℚ) (2704408596697,2709570958064), powerIntervalFromScaled (442958496445408349/1000000000000000000:ℚ) (3038380917767,3043663902654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3675626378060,3692618497371)⟩,⟨powerIntervalFromScaled (569323445802909201/1000000000000000000:ℚ) (4386310576952,4391585203260), powerIntervalFromScaled (600400383380408349/1000000000000000000:ℚ) (4740971358841,4746134278593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4386994240499,4403683155066), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4564806369356,4581332813649)⟩,⟨powerIntervalFromScaled (480452014175109201/1000000000000000000:ℚ) (3421887817798,3427243470912), powerIntervalFromScaled (515674617195308349/1000000000000000000:ℚ) (3795040212900,3800406216169)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5279602580656,5295165857362), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5447893314474,5463162651221)⟩,⟨powerIntervalFromScaled (406555505978508079/1000000000000000000:ℚ) (2680135882978,2685287216500), powerIntervalFromScaled (440042084193464319/1000000000000000000:ℚ) (3009159704097,3014434362973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3675626378060,3692618497371), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107)⟩,⟨powerIntervalFromScaled (569745818189908079/1000000000000000000:ℚ) (4391072076260,4396345472454), powerIntervalFromScaled (600439704453064319/1000000000000000000:ℚ) (4741425605396,4746588356633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4564806369356,4581332813649), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4746433400319,4762760969433)⟩,⟨powerIntervalFromScaled (476595674157308079/1000000000000000000:ℚ) (3381781243091,3387132360408), powerIntervalFromScaled (511521705323464319/1000000000000000000:ℚ) (3750411420844,3755779112123)⟩⟩])

private theorem secondLRLLRLChecked : secondLRLLRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true) false)=true :=
  by decide +kernel

private def secondLRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5447893314474,5463162651221), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5619034648386,5633980542126)⟩,⟨powerIntervalFromScaled (201579672477299379/500000000000000000:ℚ) (2647445748344,2652581722339), powerIntervalFromScaled (8724831445377881/20000000000000000:ℚ) (2971214579820,2976477808618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3955706188986,3972648471649)⟩,⟨powerIntervalFromScaled (284646276001149379/500000000000000000:ℚ) (4385962368326,4391237084297), powerIntervalFromScaled (11992057598027881/20000000000000000:ℚ) (4731761378522,4736927701288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4746433400319,4762760969433), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4931887012611,4947978508758)⟩,⟨powerIntervalFromScaled (235879774145699379/500000000000000000:ℚ) (3331696763607,3337041241614), powerIntervalFromScaled (10127751273687881/20000000000000000:ℚ) (3695469480372,3700838185156)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (49/128:ℚ) (1244743478333,1256753196243)⟩ ![
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5619034648386,5633980542126), powerIntervalFromScaled (52912499467/68526592000:ℚ) (5705676454815,5720449414898)⟩,⟨powerIntervalFromScaled (407600856226491451/1000000000000000000:ℚ) (2690223542556,2695379497996), powerIntervalFromScaled (425418057853265923/1000000000000000000:ℚ) (2863989618450,2869216696669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3955706188986,3972648471649), powerIntervalFromScaled (135197042593/205579776000:ℚ) (4027461177117,4044375721855)⟩,⟨powerIntervalFromScaled (575208225530791451/1000000000000000000:ℚ) (4452798051237,4458054822397), powerIntervalFromScaled (591750903793265923/1000000000000000000:ℚ) (4641386062139,4646584383455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4931887012611,4947978508758), powerIntervalFromScaled (74862958831/102789888000:ℚ) (5026052389469,5042011654855)⟩,⟨powerIntervalFromScaled (475444632230791451/1000000000000000000:ℚ) (3369839247120,3375188880210), powerIntervalFromScaled (494132821430765923/1000000000000000000:ℚ) (3565370564718,3570736886434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1244743478333,1256753196243), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (52912499467/68526592000:ℚ) (5705676454815,5720449414898), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5793033498416,5807625971451)⟩,⟨powerIntervalFromScaled (405204601667773133/1000000000000000000:ℚ) (2667117396021,2672262682885), powerIntervalFromScaled (84579213291211719/200000000000000000:ℚ) (2839184835469,2844402724587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135197042593/205579776000:ℚ) (4027461177117,4044375721855), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688)⟩,⟨powerIntervalFromScaled (574287927644073133/1000000000000000000:ℚ) (4442379466034,4447639131282), powerIntervalFromScaled (118143518845171719/200000000000000000:ℚ) (4629533918424,4634736246928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74862958831/102789888000:ℚ) (5026052389469,5042011654855), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5121178713961,5136996156201)⟩,⟨powerIntervalFromScaled (472267583192773133/1000000000000000000:ℚ) (3336947012298,3342292237530), powerIntervalFromScaled (98171694598131719/200000000000000000:ℚ) (3530860026883,3536224564816)⟩⟩]))

private theorem secondLRLLRRChecked : secondLRLLRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true) true)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split secondLRLLRL secondLRLLRR

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondLRLLRLChecked secondLRLLRRChecked

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (47/128:ℚ) (1137121098346,1148570978891)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5793033498416,5807625971451), powerIntervalFromScaled (53656095509/68526592000:ℚ) (5881106631088,5895511005078)⟩,⟨powerIntervalFromScaled (402589603110982913/1000000000000000000:ℚ) (2641974081363,2647107427142), powerIntervalFromScaled (210077320509509963/500000000000000000:ℚ) (2812299414032,2817506986128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688), powerIntervalFromScaled (137427830719/205579776000:ℚ) (4173060076411,4189900348488)⟩,⟨powerIntervalFromScaled (573150668769982913/1000000000000000000:ℚ) (4429515365234,4434778554731), powerIntervalFromScaled (294733387997659963/500000000000000000:ℚ) (4615199770078,4620406885823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5121178713961,5136996156201), powerIntervalFromScaled (15232452541/20557977600:ℚ) (5217267398652,5232933328941)⟩,⟨powerIntervalFromScaled (468847370724682913/1000000000000000000:ℚ) (3301651623093,3306991592321), powerIntervalFromScaled (243670059732259963/500000000000000000:ℚ) (3493896372021,3499258453616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1137121098346,1148570978891), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (53656095509/68526592000:ℚ) (5881106631088,5895511005078), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5969896699811,5984105304435)⟩,⟨powerIntervalFromScaled (399756268837940821/1000000000000000000:ℚ) (2614816683382,2619936739248), powerIntervalFromScaled (417194224821050771/1000000000000000000:ℚ) (2783357404984,2788553451663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137427830719/205579776000:ℚ) (4173060076411,4189900348488), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4246905926622,4263699533383)⟩,⟨powerIntervalFromScaled (571796845943140821/1000000000000000000:ℚ) (4414217002794,4419484312516), powerIntervalFromScaled (587998880288750771/1000000000000000000:ℚ) (4598395905364,4603608550517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15232452541/20557977600:ℚ) (5217267398652,5232933328941), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5314319846054,5329824479743)⟩,⟨powerIntervalFromScaled (465184351307140821/1000000000000000000:ℚ) (3263982538411,3269316290903), powerIntervalFromScaled (483578148064650771/1000000000000000000:ℚ) (3454509738321,3459868574776)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5969896699811,5984105304435), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6149631009097,6163424832132)⟩,⟨powerIntervalFromScaled (193851749168712257/500000000000000000:ℚ) (2500289694035,2505349125364), powerIntervalFromScaled (419569027868779593/1000000000000000000:ℚ) (2806566751655,2811772075518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4246905926622,4263699533383), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430)⟩,⟨powerIntervalFromScaled (281354184703812257/500000000000000000:ℚ) (4311951088326,4317243942099), powerIntervalFromScaled (591868105187679593/1000000000000000000:ℚ) (4642730976974,4647928840787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5314319846054,5329824479743), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5511321589727,5526473895697)⟩,⟨powerIntervalFromScaled (225699295990462257/500000000000000000:ℚ) (3123448623455,3128753526965), powerIntervalFromScaled (485126713244479593/1000000000000000000:ℚ) (3470705605361,3476065855088)⟩⟩])

private theorem secondLRLRLLChecked : secondLRLRLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6149631009097,6163424832132), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6332243106048,6345590773273)⟩,⟨powerIntervalFromScaled (190403278325890517/500000000000000000:ℚ) (2435488549581,2440510309397), powerIntervalFromScaled (412266463872754017/1000000000000000000:ℚ) (2735392669283,2740568646232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991)⟩,⟨powerIntervalFromScaled (279391338789990517/500000000000000000:ℚ) (4268013401173,4273316148525), powerIntervalFromScaled (587560042083354017/1000000000000000000:ℚ) (4593376034130,4598590313749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5511321589727,5526473895697), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5712194969912,5726954673397)⟩,⟨powerIntervalFromScaled (221335083319690517/500000000000000000:ℚ) (3035487996563,3040770175518), powerIntervalFromScaled (476097405809754017/1000000000000000000:ℚ) (3376610095767,3381960577944)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6332243106048,6345590773273), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6517739595583,6530609276067)⟩,⟨powerIntervalFromScaled (373042884799776577/1000000000000000000:ℚ) (2363191566040,2368168323990), powerIntervalFromScaled (50512221432502113/125000000000000000:ℚ) (2656465981838,2661606252533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487)⟩,⟨powerIntervalFromScaled (553997126857776577/1000000000000000000:ℚ) (4214644908040,4219958784851), powerIntervalFromScaled (72799164613502113/125000000000000000:ℚ) (4534404542024,4539637421510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5712194969912,5726954673397), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5916950860353,5931276939661)⟩,⟨powerIntervalFromScaled (432976118440376577/1000000000000000000:ℚ) (2938733559554,2943986442988), powerIntervalFromScaled (58262823134202113/125000000000000000:ℚ) (3273412450522,3278747818498)⟩⟩])

private theorem secondLRLRLRChecked : secondLRLRLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split secondLRLRLL secondLRLRLR

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLRLLChecked secondLRLRLRChecked

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6517739595583,6530609276067), powerIntervalFromScaled (28501138849/34263296000:ℚ) (6706127009592,6718486419930)⟩,⟨powerIntervalFromScaled (182208094052321109/500000000000000000:ℚ) (2283671411384,2288594939527), powerIntervalFromScaled (39506706889013707/100000000000000000:ℚ) (2570066511872,2575163768690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4862911786675,4879094899275)⟩,⟨powerIntervalFromScaled (274177670085071109/500000000000000000:ℚ) (4152001324000,4157327006473), powerIntervalFromScaled (57637195816683707/100000000000000000:ℚ) (4465983585296,4471236642820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5916950860353,5931276939661), powerIntervalFromScaled (41004565069/51394944000:ℚ) (6125599988102,6139450683060)⟩,⟨powerIntervalFromScaled (211159880895821109/500000000000000000:ℚ) (2833526242800,2838741991465), powerIntervalFromScaled (45514594241313707/100000000000000000:ℚ) (3161455689445,3166769288034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (28501138849/34263296000:ℚ) (6706127009592,6718486419930), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6897411808689,6909228217145)⟩,⟨powerIntervalFromScaled (354930354852172819/1000000000000000000:ℚ) (2197232832850,2202093910906), powerIntervalFromScaled (38517868449676269/100000000000000000:ℚ) (2476505011295,2481550903710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4862911786675,4879094899275), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204)⟩,⟨powerIntervalFromScaled (541861125546272819/1000000000000000000:ℚ) (4080261451696,4085598960025), powerIntervalFromScaled (56950020678846269/100000000000000000:ℚ) (4388303044539,4393577157018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41004565069/51394944000:ℚ) (6125599988102,6139450683060), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6338152937812,6351485757980)⟩,⟨powerIntervalFromScaled (410704600768672819/1000000000000000000:ℚ) (2720245318551,2725414703511), powerIntervalFromScaled (44323138664576269/100000000000000000:ℚ) (3041119730746,3046403474931)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6897411808689,6909228217145), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670)⟩,⟨powerIntervalFromScaled (64988116940867291/200000000000000000:ℚ) (1931022220660,1935658873814), powerIntervalFromScaled (382266213695330903/1000000000000000000:ℚ) (2449157990158,2454187903730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925)⟩,⟨powerIntervalFromScaled (103574881535767291/200000000000000000:ℚ) (3818747594491,3824112389231), powerIntervalFromScaled (569611573038430903/1000000000000000000:ℚ) (4389558523127,4394832311158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6338152937812,6351485757980), powerIntervalFromScaled (536919011/642436800:ℚ) (6775011954168,6787178672172)⟩,⟨powerIntervalFromScaled (75231133390827291/200000000000000000:ℚ) (2392095638202,2397090769533), powerIntervalFromScaled (438192100783030903/1000000000000000000:ℚ) (2990670039984,2995939217025)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8106318918211,8114165342230)⟩,⟨powerIntervalFromScaled (51962712027128469/200000000000000000:ℚ) (1392104742473,1396113460644), powerIntervalFromScaled (4612419759057463/12500000000000000:ℚ) (2325758177993,2330710373109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312)⟩,⟨powerIntervalFromScaled (92966135645488469/200000000000000000:ℚ) (3260352747439,3265685867508), powerIntervalFromScaled (7030098705382463/12500000000000000:ℚ) (4308583061726,4313876697073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6775011954168,6787178672172), powerIntervalFromScaled (3796010719/4282912000:ℚ) (7696026692870,7705320052851)⟩,⟨powerIntervalFromScaled (60139617814708469/200000000000000000:ℚ) (1723949326311,1728374652533), powerIntervalFromScaled (5254528639277463/12500000000000000:ℚ) (2814333023679,2819541389217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8106318918211,8114165342230), powerIntervalFromScaled (814772927/856582400:ℚ) (8970989568683,8975479870486)⟩,⟨powerIntervalFromScaled (39962401659866097/200000000000000000:ℚ) (948058817145,951321658629), powerIntervalFromScaled (76171209775377149/250000000000000000:ℚ) (1757490160503,1761952072886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954)⟩,⟨powerIntervalFromScaled (83402330930506097/200000000000000000:ℚ) (2781575642390,2786770965227), powerIntervalFromScaled (127579999969902149/250000000000000000:ℚ) (3737528632646,3742896667555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3796010719/4282912000:ℚ) (7696026692870,7705320052851), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8680627158176,8686289065331)⟩,⟨powerIntervalFromScaled (45746217762966097/200000000000000000:ℚ) (1155357777933,1158999778002), powerIntervalFromScaled (86428515408902149/250000000000000000:ℚ) (2114268408623,2119064880383)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8970989568683,8975479870486), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (30759739890827943/1000000000000000000:ℚ) (61372615273,61830174723), powerIntervalFromScaled (115295521565962769/500000000000000000:ℚ) (1169128047197,1172793190700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (224276854927512769/500000000000000000:ℚ) (3094692058318,3099989935168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8680627158176,8686289065331), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (30759739890827943/1000000000000000000:ℚ) (61372615273,61830174723), powerIntervalFromScaled (129813642091312769/500000000000000000:ℚ) (1390644825585,1394651473806)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3890271260347/10000000000000:ℚ) (2512787467813,2517853880714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4678663153723/10000000000000:ℚ) (3291549419543,3296887783360)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17578558341263,17624525621310)⟩,⟨powerIntervalFromScaled (250569166904282913/1000000000000000000:ℚ) (1320241509535,1324145634366), powerIntervalFromScaled (579079956695230903/1000000000000000000:ℚ) (4496713949872,4501958132363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539), powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259109768905230903/1000000000000000000:ℚ) (1386591402901,1390592292214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723), powerIntervalFromScaled (574496653/428291200:ℚ) (18858382478403,18913849248476)⟩,⟨powerIntervalFromScaled (328885324149482913/1000000000000000000:ℚ) (1965413716023,1970082229267), powerIntervalFromScaled (708012319411830903/1000000000000000000:ℚ) (6034138380847,6038585210767)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17578558341263,17624525621310), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18872489529508,18928063318731)⟩,⟨powerIntervalFromScaled (441061129666309201/1000000000000000000:ℚ) (3019359948323,3024637560382), powerIntervalFromScaled (126178008762131719/200000000000000000:ℚ) (5097293418584,5102305127418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520)⟩,⟨powerIntervalFromScaled (123254352324009201/1000000000000000000:ℚ) (467603104746,469696292427), powerIntervalFromScaled (59558209077911719/200000000000000000:ℚ) (1699621459115,1704019653554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18858382478403,18913849248476), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20427448324337,20495112049947)⟩,⟨powerIntervalFromScaled (569043543380309201/1000000000000000000:ℚ) (4383156074521,4388431511633), powerIntervalFromScaled (157518983386451719/200000000000000000:ℚ) (7051718870342,7055312012567)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18872489529508,18928063318731), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19537993513544,19598671227364)⟩,⟨powerIntervalFromScaled (135016207583350783/250000000000000000:ℚ) (4060488229348,4065828675208), powerIntervalFromScaled (80578657804334323/125000000000000000:ℚ) (5260507160776,5265437322138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16165764882730,16201752049821)⟩,⟨powerIntervalFromScaled (52332902334500783/250000000000000000:ℚ) (1014860816105,1018252448669), powerIntervalFromScaled (38117168085046823/125000000000000000:ℚ) (1759621387266,1764085592613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20427448324337,20495112049947), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21237282191856,21311463997927)⟩,⟨powerIntervalFromScaled (173890177454075783/250000000000000000:ℚ) (5879521812401,5884077433408), powerIntervalFromScaled (101988567436371823/125000000000000000:ℚ) (7425654793169,7428878679034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19537993513544,19598671227364), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (573781645795588151/1000000000000000000:ℚ) (4436651202298,4441912443578), powerIntervalFromScaled (341330556450545103/500000000000000000:ℚ) (5720688442750,5725349649531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16165764882730,16201752049821), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (236558782714188151/1000000000000000000:ℚ) (1213657255931,1217395630988), powerIntervalFromScaled (168178809000995103/500000000000000000:ℚ) (2031083515244,2035810437208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21237282191856,21311463997927), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (743710513626788151/1000000000000000000:ℚ) (6484383608469,6488481267477), powerIntervalFromScaled (434488003423745103/500000000000000000:ℚ) (8142741520863,8145181647243)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20906237253895,20977736856569)⟩,⟨powerIntervalFromScaled (606269058582247921/1000000000000000000:ℚ) (4808919817456,4814056828064), powerIntervalFromScaled (143899786975175673/200000000000000000:ℚ) (6177893431569,6182233929780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443)⟩,⟨powerIntervalFromScaled (262539269523747921/1000000000000000000:ℚ) (1413522520248,1417561349932), powerIntervalFromScaled (73313091752655673/200000000000000000:ℚ) (2303402556219,2308339663709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (443741869/302323200:ℚ) (22907795320330,22995872041637)⟩,⟨powerIntervalFromScaled (791084015533747921/1000000000000000000:ℚ) (7097468063473,7101017550044), powerIntervalFromScaled (184262490676535673/200000000000000000:ℚ) (8870103221810,8871654301656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20906237253895,20977736856569), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21256078405652,21330413229157)⟩,⟨powerIntervalFromScaled (131343533498913021/200000000000000000:ℚ) (5405449347292,5410300894468), powerIntervalFromScaled (28781362933195971/40000000000000000:ℚ) (6178334830369,6182674994524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17720857736507,17767860319077)⟩,⟨powerIntervalFromScaled (61292781287933021/200000000000000000:ℚ) (1772523441436,1777001447672), powerIntervalFromScaled (14531151292875971/40000000000000000:ℚ) (2273251340975,2278167597580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22907795320330,22995872041637), powerIntervalFromScaled (76085769667/51394944000:ℚ) (23336051179724,23427783338977)⟩,⟨powerIntervalFromScaled (171374694827613021/200000000000000000:ℚ) (7977367782040,7979997128453), powerIntervalFromScaled (37170843372475971/40000000000000000:ℚ) (8982423882776,8983829744048)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21256078405652,21330413229157), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21609039347236,21686261909435)⟩,⟨powerIntervalFromScaled (336245118862378563/500000000000000000:ℚ) (5596428723684,5601168060900), powerIntervalFromScaled (147312537674911757/200000000000000000:ℚ) (6393412585227,6397584571756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17720857736507,17767860319077), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011)⟩,⟨powerIntervalFromScaled (159484085405128563/500000000000000000:ℚ) (1879320060678,1883907129668), powerIntervalFromScaled (75396214646431757/200000000000000000:ℚ) (2399778667413,2404778596603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (23336051179724,23427783338977), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23768569823375,23864031053147)⟩,⟨powerIntervalFromScaled (440243757565978563/500000000000000000:ℚ) (8301032079641,8303286506444), powerIntervalFromScaled (190867920549151757/200000000000000000:ℚ) (9339124440462,9340055683457)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21609039347236,21686261909435), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21965123886868,22045287011911)⟩,⟨powerIntervalFromScaled (171986408085844071/250000000000000000:ℚ) (5785590492174,5790209321347), powerIntervalFromScaled (753278115870159183/1000000000000000000:ℚ) (6606785927571,6610780648410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18364412114007,18416162823415)⟩,⟨powerIntervalFromScaled (82787771021194071/250000000000000000:ℚ) (1985254000298,1989940492921), powerIntervalFromScaled (390365697020559183/1000000000000000000:ℚ) (2525446373673,2530519765698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23768569823375,23864031053147), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24205357054156,24304621456462)⟩,⟨powerIntervalFromScaled (225974669989319071/250000000000000000:ℚ) (8625908014884,8627767629317), powerIntervalFromScaled (979211560325259183/1000000000000000000:ℚ) (9697341819381,9697776454282)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564), powerIntervalFromScaled (75/128:ℚ) (3134998283829,3151801039970)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21965123886868,22045287011911), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22144338689391,22225992000177)⟩,⟨powerIntervalFromScaled (71339693721042307/100000000000000000:ℚ) (6101393527208,6105791224438), powerIntervalFromScaled (15030553470436787/20000000000000000:ℚ) (6584337689653,6588351538313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18364412114007,18416162823415), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18527228303352,18580197086284)⟩,⟨powerIntervalFromScaled (35332575992432307/100000000000000000:ℚ) (2182715842505,2187565950827), powerIntervalFromScaled (7738963642650787/20000000000000000:ℚ) (2493166795145,2498222206693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24205357054156,24304621456462), powerIntervalFromScaled (51806599673/34263296000:ℚ) (24425353191856,24526547114621)⟩,⟨powerIntervalFromScaled (93742025393922307/100000000000000000:ℚ) (9097896003256,9099150439187), powerIntervalFromScaled (19631663699324787/20000000000000000:ℚ) (9731721256968,9732107205604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3134998283829,3151801039970), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22144338689391,22225992000177), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22324335808553,22407492625236)⟩,⟨powerIntervalFromScaled (180250736992170279/250000000000000000:ℚ) (6196795321182,6201121473100), powerIntervalFromScaled (759528641054487499/1000000000000000000:ℚ) (6687141662258,6691067004836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18527228303352,18580197086284), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332)⟩,⟨powerIntervalFromScaled (89822977341195279/250000000000000000:ℚ) (2236845902442,2241736204603), powerIntervalFromScaled (393280968164087499/1000000000000000000:ℚ) (2553085729256,2558174038315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51806599673/34263296000:ℚ) (24425353191856,24526547114621), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24646418633815,24749560777318)⟩,⟨powerIntervalFromScaled (237276099553795279/250000000000000000:ℚ) (9264269955743,9265302469397), powerIntervalFromScaled (993735456262687499/1000000000000000000:ℚ) (9908485095792,9908617942267)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (77/128:ℚ) (3319244463219,3336156627661)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22324335808553,22407492625236), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22505115713626,22589789394186)⟩,⟨powerIntervalFromScaled (728528534110596691/1000000000000000000:ℚ) (6291648058925,6295900955314), powerIntervalFromScaled (191862413432107789/250000000000000000:ℚ) (6789413397336,6793248406962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18855177334538,18910619796555)⟩,⟨powerIntervalFromScaled (365176607511396691/1000000000000000000:ℚ) (2290646217262,2295574573916), powerIntervalFromScaled (99883173491332789/250000000000000000:ℚ) (2612677509667,2617796501264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24646418633815,24749560777318), powerIntervalFromScaled (156719102893/102789888000:ℚ) (24868554093932,24973663216353)⟩,⟨powerIntervalFromScaled (960736816636796691/1000000000000000000:ℚ) (9430852029894,9431657983910), powerIntervalFromScaled (251459258986282789/250000000000000000:ℚ) (10085383704378,10085508934727)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3319244463219,3336156627661), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22505115713626,22589789394186), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22686678872409,22772882812556)⟩,⟨powerIntervalFromScaled (367986705186649331/500000000000000000:ℚ) (6385930956916,6390108972705), powerIntervalFromScaled (775290402382856589/1000000000000000000:ℚ) (6891131261446,6894874200768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18855177334538,18910619796555), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122)⟩,⟨powerIntervalFromScaled (185489786232249331/500000000000000000:ℚ) (2344093845960,2349058181459), powerIntervalFromScaled (405703053939456589/1000000000000000000:ℚ) (2671918579416,2677066107038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156719102893/102789888000:ℚ) (24868554093932,24973663216353), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25091760283611,25198855200859)⟩,⟨powerIntervalFromScaled (486158624201949331/500000000000000000:ℚ) (9597619779996,9598194629371), powerIntervalFromScaled (1017887641213156589/1000000000000000000:ℚ) (10262381500312,10262769686746)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (79/128:ℚ) (3509176028278,3526151622251)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22686678872409,22772882812556), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22869025751237,22956773384310)⟩,⟨powerIntervalFromScaled (743337294951276981/1000000000000000000:ℚ) (6479623563894,6483725158413), powerIntervalFromScaled (783050581607783147/1000000000000000000:ℚ) (6992273950639,6995923171102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19186218579863,19244185030388)⟩,⟨powerIntervalFromScaled (376700525757876981/1000000000000000000:ℚ) (2397166406782,2402164708713), powerIntervalFromScaled (411791746215583147/1000000000000000000:ℚ) (2730785919878,2735959904992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25091760283611,25198855200859), powerIntervalFromScaled (158018406767/102789888000:ℚ) (25316037911785,25425137497330)⟩,⟨powerIntervalFromScaled (983845436071476981/1000000000000000000:ℚ) (9764551056286,9764890348073), powerIntervalFromScaled (1029886992909783147/1000000000000000000:ℚ) (10439588630609,10440244557275)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3509176028278,3526151622251), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22869025751237,22956773384310), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23052156814994,23141461611865)⟩,⟨powerIntervalFromScaled (75061990941214209/100000000000000000:ℚ) (6572705754172,6576729470399), powerIntervalFromScaled (395364944826809109/500000000000000000:ℚ) (7092820483970,7096374425094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19186218579863,19244185030388), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908)⟩,⟨powerIntervalFromScaled (38233919227474209/100000000000000000:ℚ) (2449842057433,2454872376118), powerIntervalFromScaled (208899236278959109/500000000000000000:ℚ) (2789257032547,2794455464082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (25316037911785,25425137497330), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25541387684931,25652510869637)⟩,⟨powerIntervalFromScaled (99532112546694209/100000000000000000:ℚ) (9931623997255,9931723370246), powerIntervalFromScaled (520917407715409109/500000000000000000:ℚ) (10616982680509,10617911036710)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (81/128:ℚ) (3704817819178,3721809210705)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23052156814994,23141461611865), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23236072527123,23326947996094)⟩,⟨powerIntervalFromScaled (151564195723481571/200000000000000000:ℚ) (6665157721290,6669102185082), powerIntervalFromScaled (15966560566845139/20000000000000000:ℚ) (7192750197305,7196207385942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19520356028531,19580897095447)⟩,⟨powerIntervalFromScaled (77579060033701571/200000000000000000:ℚ) (2502099476675,2507159924628), powerIntervalFromScaled (8474458765551139/20000000000000000:ℚ) (2847309922022,2852530855817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25541387684931,25652510869637), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25767810307093,25880976079049)⟩,⟨powerIntervalFromScaled (201348813122221571/200000000000000000:ℚ) (10098672206709,10098817022308), powerIntervalFromScaled (21074616732755139/20000000000000000:ℚ) (10794541512807,10795746893292)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3704817819178,3721809210705), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23236072527123,23326947996094), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23420773349632,23513233036342)⟩,⟨powerIntervalFromScaled (152988046128707669/200000000000000000:ℚ) (6756959971916,6760823891238), powerIntervalFromScaled (402922351491658059/500000000000000000:ℚ) (7292042737413,7295401787000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19520356028531,19580897095447), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999)⟩,⟨powerIntervalFromScaled (78673716156867669/200000000000000000:ℚ) (2553917847152,2559006598514), powerIntervalFromScaled (214782426074508059/500000000000000000:ℚ) (2904923080129,2910164638359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25767810307093,25880976079049), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25995306479895,26110533884252)⟩,⟨powerIntervalFromScaled (203622801728107669/200000000000000000:ℚ) (10265715641835,10266108824713), powerIntervalFromScaled (532787393887158059/500000000000000000:ℚ) (10972243261032,10973730166291)⟩⟩])

private theorem secondRRLRLLLChecked : secondRRLRLLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (165/256:ℚ) (3855311148920,3872282151805)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23420773349632,23513233036342), powerIntervalFromScaled (203607878457/137053184000:ℚ) (23513418321268,23606675208103)⟩,⟨powerIntervalFromScaled (155542789797260391/200000000000000000:ℚ) (6922668581914,6926382529322), powerIntervalFromScaled (401957710029079763/500000000000000000:ℚ) (7266516532629,7269901001061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999), powerIntervalFromScaled (112748544751/82231910400:ℚ) (19772993383105,19835498827421)⟩,⟨powerIntervalFromScaled (80899064172740391/200000000000000000:ℚ) (2660290186394,2665432265214), powerIntervalFromScaled (213398890994979763/500000000000000000:ℚ) (2877588614430,2882820597303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25995306479895,26110533884252), powerIntervalFromScaled (106861459031/68526592000:ℚ) (26109457366388,26225722746663)⟩,⟨powerIntervalFromScaled (207033452402520391/200000000000000000:ℚ) (10517870587728,10518646195278), powerIntervalFromScaled (532910086957079763/500000000000000000:ℚ) (10975934601391,10977427399544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (165/256:ℚ) (3855311148920,3872282151805), powerIntervalFromScaled (83/128:ℚ) (3906194159400,3923152091936)⟩ ![
    ⟨⟨powerIntervalFromScaled (203607878457/137053184000:ℚ) (23513418321268,23606675208103), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23606259743108,23700317230434)⟩,⟨powerIntervalFromScaled (24413809183477163/31250000000000000:ℚ) (6968658666280,6972329960563), powerIntervalFromScaled (20189553502271013/25000000000000000:ℚ) (7315054870976,7318390893623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112748544751/82231910400:ℚ) (19772993383105,19835498827421), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19857593642945,19920760270795)⟩,⟨powerIntervalFromScaled (3181245312929447/7812500000000000:ℚ) (2686348060708,2691502247037), powerIntervalFromScaled (10740661103173513/25000000000000000:ℚ) (2905532445533,2910774212937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106861459031/68526592000:ℚ) (26109457366388,26225722746663), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26223876902564,26341185041369)⟩,⟨powerIntervalFromScaled (32526431199477163/31250000000000000:ℚ) (10602262588414,10603168172561), powerIntervalFromScaled (26791723029608513/25000000000000000:ℚ) (11064033037590,11065667014454)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3906194159400,3923152091936), powerIntervalFromScaled (167/256:ℚ) (3957437070885,3974378754591)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23606259743108,23700317230434), powerIntervalFromScaled (204351474499/137053184000:ℚ) (23699297672505,23794159165330)⟩,⟨powerIntervalFromScaled (784749256534327521/1000000000000000000:ℚ) (7014475852053,7018104213838), powerIntervalFromScaled (4056141536858107/5000000000000000:ℚ) (7363422421094,7366709701673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19857593642945,19920760270795), powerIntervalFromScaled (565973511881/411159552000:ℚ) (19942387909269,20006218924378)⟩,⟨powerIntervalFromScaled (409882646518027521/1000000000000000000:ℚ) (2712284491914,2717450363107), powerIntervalFromScaled (2162171416382107/5000000000000000:ℚ) (2933354938661,2938606058591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26223876902564,26341185041369), powerIntervalFromScaled (321883680967/205579776000:ℚ) (26338565175455,26456920862487)⟩,⟨powerIntervalFromScaled (1046510972479927521/1000000000000000000:ℚ) (10686667697335,10687704261072), powerIntervalFromScaled (5387522385436607/5000000000000000:ℚ) (11152153875107,11153930093127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (167/256:ℚ) (3957437070885,3974378754591), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (204351474499/137053184000:ℚ) (23699297672505,23794159165330), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23792532166723,23888201074687)⟩,⟨powerIntervalFromScaled (394118002017534777/500000000000000000:ℚ) (7060117806259,7063702966218), powerIntervalFromScaled (162970777284413887/200000000000000000:ℚ) (7411616761040,7414855013726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (565973511881/411159552000:ℚ) (19942387909269,20006218924378), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317)⟩,⟨powerIntervalFromScaled (206272513855734777/500000000000000000:ℚ) (2738097048905,2743274189880), powerIntervalFromScaled (87044252877013887/200000000000000000:ℚ) (2961053584509,2966313632922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321883680967/205579776000:ℚ) (26338565175455,26456920862487), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26453522271945,26572930303978)⟩,⟨powerIntervalFromScaled (526081377165034777/500000000000000000:ℚ) (10771083354343,10772251889351), powerIntervalFromScaled (216665361870233887/200000000000000000:ℚ) (11240294483563,11242213993568)⟩⟩]))

private theorem secondRRLRLLRChecked : secondRRLRLLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLRLL : SmallRowFastTree := .split secondRRLRLLL secondRRLRLLR

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLLChecked secondRRLRLLRChecked

private def secondRRLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (169/256:ℚ) (4061004065680,4077903617610)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23792532166723,23888201074687), powerIntervalFromScaled (205095070541/137053184000:ℚ) (23885963282940,23982443020312)⟩,⟨powerIntervalFromScaled (79170210361803791/100000000000000000:ℚ) (7105582214166,7109123912963), powerIntervalFromScaled (409229420981173427/500000000000000000:ℚ) (7459635487099,7462824436481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317), powerIntervalFromScaled (568204300007/411159552000:ℚ) (20112558706252,20177728126652)⟩,⟨powerIntervalFromScaled (41518651127813791/100000000000000000:ℚ) (2763783328400,2768971331594), powerIntervalFromScaled (218993676298173427/500000000000000000:ℚ) (2988625901234,2993894462008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26453522271945,26572930303978), powerIntervalFromScaled (323182984841/205579776000:ℚ) (26568748278769,26689213459645)⟩,⟨powerIntervalFromScaled (105780111414023791/100000000000000000:ℚ) (10855507014863,10856808501532), powerIntervalFromScaled (544567942947823427/500000000000000000:ℚ) (11328452248076,11330516089305)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (169/256:ℚ) (4061004065680,4077903617610), powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758)⟩ ![
    ⟨⟨powerIntervalFromScaled (205095070541/137053184000:ℚ) (23885963282940,23982443020312), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23979591078246,24076885063916)⟩,⟨powerIntervalFromScaled (397573761355779549/500000000000000000:ℚ) (7150866779145,7154364767384), powerIntervalFromScaled (10275539236361651/12500000000000000:ℚ) (7507476213636,7510615594660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (568204300007/411159552000:ℚ) (20112558706252,20177728126652), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20197935359094,20263778807312)⟩,⟨powerIntervalFromScaled (208903532521379549/500000000000000000:ℚ) (2789340954555,2794539419882), powerIntervalFromScaled (5509156415606651/12500000000000000:ℚ) (3016069434081,3021346098968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (323182984841/205579776000:ℚ) (26568748278769,26689213459645), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26684243282518,26805770423133)⟩,⟨powerIntervalFromScaled (531713011147229549/500000000000000000:ℚ) (10939936149722,10941371557174), powerIntervalFromScaled (13686645935382901/12500000000000000:ℚ) (11416624569096,11418833769215)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758), powerIntervalFromScaled (171/256:ℚ) (4166015052806,4182859464036)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23979591078246,24076885063916), powerIntervalFromScaled (205838666583/137053184000:ℚ) (24073415609644,24171527267119)⟩,⟨powerIntervalFromScaled (199643057231181079/250000000000000000:ℚ) (7195969222502,7199423260682), powerIntervalFromScaled (165121348474460101/200000000000000000:ℚ) (7555136572939,7558226130867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20197935359094,20263778807312), powerIntervalFromScaled (570435088133/411159552000:ℚ) (20283506262793,20350026962124)⟩,⟨powerIntervalFromScaled (105101664252381079/250000000000000000:ℚ) (2814767578581,2819976113389), powerIntervalFromScaled (88691342374560101/200000000000000000:ℚ) (3043381755017,3048666123603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26684243282518,26805770423133), powerIntervalFromScaled (21632152581/13705318400:ℚ) (26800007369636,26922601287933)⟩,⟨powerIntervalFromScaled (267259362337981079/250000000000000000:ℚ) (11024368244966,11025938531077), powerIntervalFromScaled (220142828890740101/200000000000000000:ℚ) (11504808862227,11507164437352)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (171/256:ℚ) (4166015052806,4182859464036), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (205838666583/137053184000:ℚ) (24073415609644,24171527267119), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24167436934051,24266369691447)⟩,⟨powerIntervalFromScaled (801976190045685147/1000000000000000000:ℚ) (7240887283340,7244297141799), powerIntervalFromScaled (414574808827410093/500000000000000000:ℚ) (7602614215084,7605653705438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (570435088133/411159552000:ℚ) (20283506262793,20350026962124), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803)⟩,⟨powerIntervalFromScaled (422985255360585147/1000000000000000000:ℚ) (2840060878387,2845279097410), powerIntervalFromScaled (223079957095210093/500000000000000000:ℚ) (3070560462377,3075852142038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21632152581/13705318400:ℚ) (26800007369636,26922601287933), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26916040626420,27039706147380)⟩,⟨powerIntervalFromScaled (1074635366044885147/1000000000000000000:ℚ) (11108800801692,11110506913113), powerIntervalFromScaled (553241631624060093/500000000000000000:ℚ) (11593002558062,11595505512777)⟩⟩]))

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (173/256:ℚ) (4272472923226,4289248990106)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24167436934051,24266369691447), powerIntervalFromScaled (1652658101/1096425472:ℚ) (24261655108298,24361412398336)⟩,⟨powerIntervalFromScaled (402679687019918243/500000000000000000:ℚ) (7285618718416,7288984177280), powerIntervalFromScaled (832671730248670927/1000000000000000000:ℚ) (7649906807789,7652895996303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803), powerIntervalFromScaled (572665876259/411159552000:ℚ) (20455231066025,20523115956961)⟩,⟨powerIntervalFromScaled (212771414226868243/500000000000000000:ℚ) (2865218558217,2870446083534), powerIntervalFromScaled (448842086111170927/1000000000000000000:ℚ) (3097603180528,3102901786382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26916040626420,27039706147380), powerIntervalFromScaled (325781592589/205579776000:ℚ) (27032343139023,27157085094652)⟩,⟨powerIntervalFromScaled (540109871638368243/500000000000000000:ℚ) (11193231335872,11195074208055), powerIntervalFromScaled (1112238999880270927/1000000000000000000:ℚ) (11681203102006,11683854429386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (173/256:ℚ) (4272472923226,4289248990106), powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358)⟩ ![
    ⟨⟨powerIntervalFromScaled (1652658101/1096425472:ℚ) (24261655108298,24361412398336), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24356070189128,24456655449128)⟩,⟨powerIntervalFromScaled (404360874523893349/500000000000000000:ℚ) (7330161301998,7333482151133), powerIntervalFromScaled (418086522916763603/500000000000000000:ℚ) (7697012036272,7699950698844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (572665876259/411159552000:ℚ) (20455231066025,20523115956961), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20541385086941,20609956928101)⟩,⟨powerIntervalFromScaled (214039672410243349/500000000000000000:ℚ) (2890238348312,2895474809299), powerIntervalFromScaled (225751596865413603/500000000000000000:ℚ) (3124507559527,3129812714393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325781592589/205579776000:ℚ) (27032343139023,27157085094652), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27148914993455,27274738222774)⟩,⟨powerIntervalFromScaled (542895276060143349/500000000000000000:ℚ) (11277657378199,11279637935415), powerIntervalFromScaled (558990661599063603/500000000000000000:ℚ) (11769407954125,11772208635758)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358), powerIntervalFromScaled (175/256:ℚ) (4380380539974,4397074865695)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24356070189128,24456655449128), powerIntervalFromScaled (207325858667/137053184000:ℚ) (24450682233201,24552098905075)⟩,⟨powerIntervalFromScaled (162412656676648109/200000000000000000:ℚ) (7374512825726,7377788864683), powerIntervalFromScaled (167930706054940559/200000000000000000:ℚ) (7743927603122,7746815525759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20541385086941,20609956928101), powerIntervalFromScaled (114979332877/82231910400:ℚ) (20627733601482,20696995635623)⟩,⟨powerIntervalFromScaled (86118954632908109/200000000000000000:ℚ) (2915118004578,2920363037863), powerIntervalFromScaled (90828640665900559/200000000000000000:ℚ) (3151271274810,3156582609159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27148914993455,27274738222774), powerIntervalFromScaled (327080896463/205579776000:ℚ) (27265756275581,27392665624619)⟩,⟨powerIntervalFromScaled (218269552763188109/200000000000000000:ℚ) (11362076473919,11364195629285), powerIntervalFromScaled (224742040445820559/200000000000000000:ℚ) (11857614588986,11860565594989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4380380539974,4397074865695), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (207325858667/137053184000:ℚ) (24450682233201,24552098905075), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24545491297089,24647742827336)⟩,⟨powerIntervalFromScaled (815383945531582113/1000000000000000000:ℚ) (7418671098482,7421902136447), powerIntervalFromScaled (421556574810635997/500000000000000000:ℚ) (7790651228164,7793488206935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114979332877/82231910400:ℚ) (20627733601482,20696995635623), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819)⟩,⟨powerIntervalFromScaled (433089082359682113/1000000000000000000:ℚ) (2939855308266,2945108557681), powerIntervalFromScaled (228381040684785997/500000000000000000:ℚ) (3177892026876,3183209178786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (327080896463/205579776000:ℚ) (27265756275581,27392665624619), powerIntervalFromScaled (819326371/513949440:ℚ) (27382867071120,27510867392904)⟩,⟨powerIntervalFromScaled (1096891349769582113/1000000000000000000:ℚ) (11446486182675,11448744838177), powerIntervalFromScaled (564712803089035997/500000000000000000:ℚ) (11945820495495,11948922784543)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (177/256:ℚ) (4489740738740,4506339734872)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24545491297089,24647742827336), powerIntervalFromScaled (208069454709/137053184000:ℚ) (24640497437281,24743587276981)⟩,⟨powerIntervalFromScaled (102335463018389929/125000000000000000:ℚ) (7462633946249,7465819801990), powerIntervalFromScaled (846551870103537637/1000000000000000000:ℚ) (7837180648327,7839966489310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819), powerIntervalFromScaled (577127452511/411159552000:ℚ) (20801014353111,20871666520878)⟩,⟨powerIntervalFromScaled (54445280180902429/125000000000000000:ℚ) (2964448065648,2969709182181), powerIntervalFromScaled (459359794493237637/1000000000000000000:ℚ) (3204367540981,3209690156089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27382867071120,27510867392904), powerIntervalFromScaled (109460066779/68526592000:ℚ) (27500247465652,27629343620194)⟩,⟨powerIntervalFromScaled (137802660193777429/125000000000000000:ℚ) (11530884078338,11533283124852), powerIntervalFromScaled (1135127504424837637/1000000000000000000:ℚ) (12034023176743,12037277696085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (177/256:ℚ) (4489740738740,4506339734872), powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406)⟩ ![
    ⟨⟨powerIntervalFromScaled (208069454709/137053184000:ℚ) (24640497437281,24743587276981), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24735700710180,24839632314988)⟩,⟨powerIntervalFromScaled (410981264026228393/500000000000000000:ℚ) (7506399211996,7509539713812), powerIntervalFromScaled (42498482906591447/50000000000000000:ℚ) (7883513617522,7886248136754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (577127452511/411159552000:ℚ) (20801014353111,20871666520878), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20887946710793,20959298828883)⟩,⟨powerIntervalFromScaled (219007109817728393/500000000000000000:ℚ) (2988894107730,2994162749479), powerIntervalFromScaled (23096815476066447/50000000000000000:ℚ) (3230695566854,3236023298307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109460066779/68526592000:ℚ) (27500247465652,27629343620194), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27617897544614,27748094398902)⟩,⟨powerIntervalFromScaled (553968765444778393/500000000000000000:ℚ) (11615267748880,11617808066198), powerIntervalFromScaled (57040793326161447/50000000000000000:ℚ) (12122220149866,12125627835349)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406), powerIntervalFromScaled (179/256:ℚ) (4600556328440,4617046216446)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24735700710180,24839632314988), powerIntervalFromScaled (208813050751/137053184000:ℚ) (24831101172104,24935878002245)⟩,⟨powerIntervalFromScaled (412610193117800513/500000000000000000:ℚ) (7549964755539,7553059741206), powerIntervalFromScaled (213341620073470569/250000000000000000:ℚ) (7929647906513,7932330929937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20887946710793,20959298828883), powerIntervalFromScaled (579358240637/411159552000:ℚ) (20975073803285,21047129133813)⟩,⟨powerIntervalFromScaled (220222493148450513/500000000000000000:ℚ) (3013191289946,3018467122068), powerIntervalFromScaled (116122898362670569/250000000000000000:ℚ) (3256873878403,3262206386813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27617897544614,27748094398902), powerIntervalFromScaled (329679504211/205579776000:ℚ) (27735817393298,27867119821290)⟩,⟨powerIntervalFromScaled (556720034839500513/500000000000000000:ℚ) (11699634796205,11702317253056), powerIntervalFromScaled (286622665549595569/250000000000000000:ℚ) (12210408945889,12213970721979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4600556328440,4617046216446), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (208813050751/137053184000:ℚ) (24831101172104,24935878002245), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24926698879288,25032324399550)⟩,⟨powerIntervalFromScaled (20711431196223347/25000000000000000:ℚ) (7593328453424,7596377770146), powerIntervalFromScaled (21418557583828741/25000000000000000:ℚ) (7975581302796,7978212666212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (579358240637/411159552000:ℚ) (20975073803285,21047129133813), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543)⟩,⟨powerIntervalFromScaled (11071362774175847/25000000000000000:ℚ) (3037337491879,3042620186544), powerIntervalFromScaled (11675640336311241/25000000000000000:ℚ) (3282900273441,3288237226834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (27735817393298,27867119821290), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27854007096858,27986419979469)⟩,⟨powerIntervalFromScaled (27973221749208347/25000000000000000:ℚ) (11783982836007,11786808290083), powerIntervalFromScaled (28803796533626241/25000000000000000:ℚ) (12298587109582,12302303889387)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (181/256:ℚ) (4712830091770,4729196904484)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24926698879288,25032324399550), powerIntervalFromScaled (209556646793/137053184000:ℚ) (25022493887882,25128971567610)⟩,⟨powerIntervalFromScaled (207918270551760951/250000000000000000:ℚ) (7636488198807,7639491703156), powerIntervalFromScaled (215024273561808163/250000000000000000:ℚ) (8021311610483,8023891159494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543), powerIntervalFromScaled (34211119339/24185856000:ℚ) (21149912432815,21223383993845)⟩,⟨powerIntervalFromScaled (111310690835585951/250000000000000000:ℚ) (3061330616984,3066619853322), powerIntervalFromScaled (117384584217683163/250000000000000000:ℚ) (3308772573423,3314113647192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27854007096858,27986419979469), powerIntervalFromScaled (66195761617/41115955200:ℚ) (27972466740306,28105994965398)⟩,⟨powerIntervalFromScaled (281100975991010951/250000000000000000:ℚ) (11868309497631,11871278795609), powerIntervalFromScaled (289449858506508163/250000000000000000:ℚ) (12386752199327,12390624884619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4712830091770,4729196904484), powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932)⟩ ![
    ⟨⟨powerIntervalFromScaled (209556646793/137053184000:ℚ) (25022493887882,25128971567610), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25118486253953,25225819567046)⟩,⟨powerIntervalFromScaled (208716964696349573/250000000000000000:ℚ) (7679441901333,7682399459203), powerIntervalFromScaled (86343082008578887/100000000000000000:ℚ) (8066836650186,8069364240146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34211119339/24185856000:ℚ) (21149912432815,21223383993845), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21237624089666,21311808678387)⟩,⟨powerIntervalFromScaled (111902428319674573/250000000000000000:ℚ) (3085168592319,3090464056373), powerIntervalFromScaled (47202973121988887/100000000000000000:ℚ) (3334488623179,3339833500030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (27972466740306,28105994965398), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28091196408513,28225844870886)⟩,⟨powerIntervalFromScaled (282466286006949573/250000000000000000:ℚ) (11952612423930,11955726401498), powerIntervalFromScaled (116343335046978887/100000000000000000:ℚ) (12474901786965,12478931268203)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932), powerIntervalFromScaled (183/256:ℚ) (4826564785736,4842794368817)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25118486253953,25225819567046), powerIntervalFromScaled (42060048567/27410636800:ℚ) (25214676033483,25322868458386)⟩,⟨powerIntervalFromScaled (838041547218175727/1000000000000000000:ℚ) (7722187487020,7725098973572), powerIntervalFromScaled (866743448148816869/1000000000000000000:ℚ) (8112154258901,8114629754862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21237624089666,21311808678387), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21325530720956,21400431618734)⟩,⟨powerIntervalFromScaled (449955330789475727/1000000000000000000:ℚ) (3108849368281,3114150752953), powerIntervalFromScaled (474499764183616869/1000000000000000000:ℚ) (3360046290668,3365394660573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28091196408513,28225844870886), powerIntervalFromScaled (110759370653/68526592000:ℚ) (28210196186211,28345969787595)⟩,⟨powerIntervalFromScaled (1135312562674175727/1000000000000000000:ℚ) (12036889271123,12040148753003), powerIntervalFromScaled (1169053581069716869/1000000000000000000:ℚ) (12563033457682,12567220614031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4826564785736,4842794368817), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (42060048567/27410636800:ℚ) (25214676033483,25322868458386), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25311063282373,25420118302070)⟩,⟨powerIntervalFromScaled (420597058648412461/500000000000000000:ℚ) (7764722898147,7767588197752), powerIntervalFromScaled (108754368235542127/125000000000000000:ℚ) (8157262289888,8159685566552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21325530720956,21400431618734), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350)⟩,⟨powerIntervalFromScaled (226139793022062461/500000000000000000:ℚ) (3132370918360,3137677923363), powerIntervalFromScaled (59618550451542127/125000000000000000:ℚ) (3385443466723,3390795026871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (28210196186211,28345969787595), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28329466157993,28466369807036)⟩,⟨powerIntervalFromScaled (570373066284812461/500000000000000000:ℚ) (12121137708666,12124543508637), powerIntervalFromScaled (146832512047617127/125000000000000000:ℚ) (12651144809847,12655490509207)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (185/256:ℚ) (4941763142172,4957841155536)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25311063282373,25420118302070), powerIntervalFromScaled (211043838877/137053184000:ℚ) (25407648056438,25517569158451)⟩,⟨powerIntervalFromScaled (52770346185541301/62500000000000000:ℚ) (7807046093144,7809865099335), powerIntervalFromScaled (6986442247263421/8000000000000000:ℚ) (8202158612584,8204529554246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21501929145424,21578272524596)⟩,⟨powerIntervalFromScaled (28411403085410051/62500000000000000:ℚ) (3155731238888,3161043570695), powerIntervalFromScaled (3835004940179421/8000000000000000:ℚ) (3410678064828,3416032519570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28329466157993,28466369807036), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28449006408313,28587045020572)⟩,⟨powerIntervalFromScaled (71635364158166301/62500000000000000:ℚ) (12205355419115,12208908340040), powerIntervalFromScaled (9442022936960221/8000000000000000:ℚ) (12739233454911,12743738553935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4941763142172,4957841155536), powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067)⟩ ![
    ⟨⟨powerIntervalFromScaled (211043838877/137053184000:ℚ) (25407648056438,25517569158451), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25504430411414,25615221087792)⟩,⟨powerIntervalFromScaled (847435782334898477/1000000000000000000:ℚ) (7849155046483,7851927661896), powerIntervalFromScaled (219138605249901433/250000000000000000:ℚ) (8246841112475,8249159612968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21501929145424,21578272524596), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21590421057647,21667490618729)⟩,⟨powerIntervalFromScaled (456863891233498477/1000000000000000000:ℚ) (3178928348807,3184245720594), powerIntervalFromScaled (120445343523326433/250000000000000000:ℚ) (3435748020867,3441105081667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28449006408313,28587045020572), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28568817021486,28707995519418)⟩,⟨powerIntervalFromScaled (1151571617522398477/1000000000000000000:ℚ) (12289540098000,12293240931850), powerIntervalFromScaled (296457966040551433/250000000000000000:ℚ) (12827297017256,12831962361374)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067), powerIntervalFromScaled (187/256:ℚ) (5058427868245,5074339787460)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25504430411414,25615221087792), powerIntervalFromScaled (12458084407/8061952000:ℚ) (25601410402951,25713074150269)⟩,⟨powerIntervalFromScaled (42526240882466163/50000000000000000:ℚ) (7891047748570,7893773884895), powerIntervalFromScaled (879782334102773867/1000000000000000000:ℚ) (8291307690995,8293573653645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21590421057647,21667490618729), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21679108182402,21756907225909)⟩,⟨powerIntervalFromScaled (22956194113631163/50000000000000000:ℚ) (3201960289427,3207282421027), powerIntervalFromScaled (484165641666773867/1000000000000000000:ℚ) (3460651292918,3466010678299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28568817021486,28707995519418), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28688898081689,28829221394642)⟩,⟨powerIntervalFromScaled (57848173932826163/50000000000000000:ℚ) (12373689453691,12377538981567), powerIntervalFromScaled (1191397058540073867/1000000000000000000:ℚ) (12915333134079,12920159557521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5058427868245,5074339787460), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (12458084407/8061952000:ℚ) (25601410402951,25713074150269), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25698588086620,25811128405969)⟩,⟨powerIntervalFromScaled (853592615316463117/1000000000000000000:ℚ) (7932722205643,7935401783566), powerIntervalFromScaled (176597797664555919/200000000000000000:ℚ) (8335556265438,8337769603001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21679108182402,21756907225909), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192)⟩,⟨powerIntervalFromScaled (461362393261563117/1000000000000000000:ℚ) (3224825124216,3230151742063), powerIntervalFromScaled (97305677749015919/200000000000000000:ℚ) (3485385861023,3490747296517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28688898081689,28829221394642), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28809249672962,28950722737166)⟩,⟨powerIntervalFromScaled (1162341383190263117/1000000000000000000:ℚ) (12457801207278,12461800199438), powerIntervalFromScaled (239389684288495919/200000000000000000:ℚ) (13003339455271,13008327781092)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (189/256:ℚ) (5176561646935,5192292764602)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25698588086620,25811128405969), powerIntervalFromScaled (212531030961/137053184000:ℚ) (25795963517908,25909383914893)⟩,⟨powerIntervalFromScaled (428319572945298531/500000000000000000:ℚ) (7974176439674,7976809388824), powerIntervalFromScaled (886174351924621829/1000000000000000000:ℚ) (8379584768835,8381745403452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192), powerIntervalFromScaled (590512181267/411159552000:ℚ) (21857068306555,21936336235532)⟩,⟨powerIntervalFromScaled (231789697562998531/500000000000000000:ℚ) (3247520938572,3252851775646), powerIntervalFromScaled (488869583988521829/1000000000000000000:ℚ) (3509949726976,3515312945069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28809249672962,28950722737166), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28929871879210,29072499637764)⟩,⟨powerIntervalFromScaled (583852652262398531/500000000000000000:ℚ) (12541873092447,12546022308331), powerIntervalFromScaled (1202485924211721829/1000000000000000000:ℚ) (13091313643286,13096464683387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5176561646935,5192292764602), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (212531030961/137053184000:ℚ) (25795963517908,25909383914893), powerIntervalFromScaled (106451414491/68526592000:ℚ) (25893536752222,26007840736954)⟩,⟨powerIntervalFromScaled (429832190036669049/500000000000000000:ℚ) (8015408488257,8017994747152), powerIntervalFromScaled (177867678666437397/200000000000000000:ℚ) (8423391149881,8425499013018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (21857068306555,21936336235532), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787)⟩,⟨powerIntervalFromScaled (232887429469019049/500000000000000000:ℚ) (3270045839610,3275380635389), powerIntervalFromScaled (98237839243097397/200000000000000000:ℚ) (3534340914128,3539705654209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28929871879210,29072499637764), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29050764784199,29194552187065)⟩,⟨powerIntervalFromScaled (586527608101769049/500000000000000000:ℚ) (12625902855357,12630203043611), powerIntervalFromScaled (241601907668657397/200000000000000000:ℚ) (13179253373036,13184567928188)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (191/256:ℚ) (5296167137510,5311702564614)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (25893536752222,26007840736954), powerIntervalFromScaled (213274627003/137053184000:ℚ) (25991307844885,26106498931978)⟩,⟨powerIntervalFromScaled (431334144356621917/500000000000000000:ℚ) (8056416404528,8058955920520), powerIntervalFromScaled (892481081125529757/1000000000000000000:ℚ) (8466973372813,8469028405211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787), powerIntervalFromScaled (592742969393/411159552000:ℚ) (22035809991038,22116560064711)⟩,⟨powerIntervalFromScaled (233974377957621917/500000000000000000:ℚ) (3292397955967,3297736456368), powerIntervalFromScaled (493487194398829757/1000000000000000000:ℚ) (3558557467172,3563923475477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29050764784199,29194552187065), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29171928471560,29316880475554)⟩,⟨powerIntervalFromScaled (589195545955471917/500000000000000000:ℚ) (12709888254527,12714340153028), powerIntervalFromScaled (1213519235483129757/1000000000000000000:ℚ) (13267156331758,13272635191628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5296167137510,5311702564614), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (213274627003/137053184000:ℚ) (25991307844885,26106498931978), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26089276851141,26205358559704)⟩,⟨powerIntervalFromScaled (173130168560632221/200000000000000000:ℚ) (8097198257050,8099690986270), powerIntervalFromScaled (89560238404053481/100000000000000000:ℚ) (8510329417337,8512331568958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (22035809991038,22116560064711), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960)⟩,⟨powerIntervalFromScaled (94020211483692221/200000000000000000:ℚ) (3314575437587,3319917394915), powerIntervalFromScaled (49576354766613481/100000000000000000:ℚ) (3582597451961,3587964481519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29171928471560,29316880475554), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29293363024790,29439484593568)⟩,⟨powerIntervalFromScaled (236742581094132221/200000000000000000:ℚ) (12793827060709,12798431396591), powerIntervalFromScaled (121901498742693481/100000000000000000:ℚ) (13355020218913,13360664162085)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (193/256:ℚ) (5417246975982,5432571643221)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26089276851141,26205358559704), powerIntervalFromScaled (42803644609/27410636800:ℚ) (26187443826154,26304419679786)⟩,⟨powerIntervalFromScaled (868612013479711051/1000000000000000000:ℚ) (8137752129736,8140198037039), powerIntervalFromScaled (179740454193259511/200000000000000000:ℚ) (8553457278524,8555406508492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960), powerIntervalFromScaled (594973757519/411159552000:ℚ) (22215333707505,22297579223090)⟩,⟨powerIntervalFromScaled (472231734950911051/1000000000000000000:ℚ) (3336576455542,3341921628431), powerIntervalFromScaled (99603645059339511/200000000000000000:ℚ) (3606458955306,3611826765888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29293363024790,29439484593568), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29415068527248,29562364631305)⟩,⟨powerIntervalFromScaled (1189020630844611051/1000000000000000000:ℚ) (12877717056786,12882474546466), powerIntervalFromScaled (244899353223639511/200000000000000000:ℚ) (13442842746069,13448652540068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5417246975982,5432571643221), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (42803644609/27410636800:ℚ) (26187443826154,26304419679786), powerIntervalFromScaled (107195010533/68526592000:ℚ) (26285808825005,26403682351790)⟩,⟨powerIntervalFromScaled (871551772021835889/1000000000000000000:ℚ) (8178076121753,8180475180665), powerIntervalFromScaled (450890355472242921/500000000000000000:ℚ) (8596354966726,8598251243279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (22215333707505,22297579223090), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559)⟩,⟨powerIntervalFromScaled (474340760156935889/1000000000000000000:ℚ) (3358399201835,3363747355198), powerIntervalFromScaled (250125598360692921/500000000000000000:ℚ) (3630140084808,3635508442870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29415068527248,29562364631305), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29537045062162,29685520678813)⟩,⟨powerIntervalFromScaled (1194314242131235889/1000000000000000000:ℚ) (12961556037654,12966467386854), powerIntervalFromScaled (614982271823392921/500000000000000000:ℚ) (13530621636786,13536598038103)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (195/256:ℚ) (5539803775552,5554902434640)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (26285808825005,26403682351790), powerIntervalFromScaled (214761819087/137053184000:ℚ) (26384371902696,26503146635198)⟩,⟨powerIntervalFromScaled (10930876123107273/12500000000000000:ℚ) (8218168347426,8220520540083), powerIntervalFromScaled (28276177286469797/31250000000000000:ℚ) (8639020507480,8640863807910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22395639926124,22479394218725)⟩,⟨powerIntervalFromScaled (5955351310248523/12500000000000000:ℚ) (3380041889217,3385392794188), powerIntervalFromScaled (1962743873123959/3906250000000000:ℚ) (3653638968664,3659007647290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29537045062162,29685520678813), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29659292712624,29808952826002)⟩,⟨powerIntervalFromScaled (14994921419553523/12500000000000000:ℚ) (13045341810113,13050407713888), powerIntervalFromScaled (38606821632732297/31250000000000000:ℚ) (13618354626512,13624498380629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5539803775552,5554902434640), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (214761819087/137053184000:ℚ) (26384371902696,26503146635198), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26483133114149,26602812589405)⟩,⟨powerIntervalFromScaled (877366938518596977/1000000000000000000:ℚ) (8258026936155,8260332253255), powerIntervalFromScaled (28371035217977391/31250000000000000:ℚ) (8681451941430,8683242252033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22395639926124,22479394218725), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850)⟩,⟨powerIntervalFromScaled (478493740861396977/1000000000000000000:ℚ) (3401502751014,3406856184892), powerIntervalFromScaled (985648241054251/1953125000000000:ℚ) (3676953755507,3682322534357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29659292712624,29808952826002), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29781811561592,29932661162636)⟩,⟨powerIntervalFromScaled (1204859019511396977/1000000000000000000:ℚ) (13129072192757,13134293335522), powerIntervalFromScaled (19388406004662133/15625000000000000:ℚ) (13706039462477,13712351303889)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (197/256:ℚ) (5663840127038,5678697351991)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26483133114149,26602812589405), powerIntervalFromScaled (215505415129/137053184000:ℚ) (26582092514206,26702680273722)⟩,⟨powerIntervalFromScaled (880242289728226921/1000000000000000000:ℚ) (8297650032332,8299908473073), powerIntervalFromScaled (455443520929167951/500000000000000000:ℚ) (8723647324238,8725384640256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22576729115582,22662005558094)⟩,⟨powerIntervalFromScaled (480537640339626921/1000000000000000000:ℚ) (3422780040948,3428135787141), powerIntervalFromScaled (253409785147767951/500000000000000000:ℚ) (3700082614225,3705451279477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29781811561592,29932661162636), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29904601691894,30056645778339)⟩,⟨powerIntervalFromScaled (1210110134472526921/1000000000000000000:ℚ) (13212745015869,13218122071420), powerIntervalFromScaled (623141796160017951/500000000000000000:ℚ) (13793673903589,13800154555828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5663840127038,5678697351991), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (215505415129/137053184000:ℚ) (26582092514206,26702680273722), powerIntervalFromScaled (4317544263/2741063680:ℚ) (26681250157629,26802749747373)⟩,⟨powerIntervalFromScaled (883096115310612689/1000000000000000000:ℚ) (8337035795252,8339247367281), powerIntervalFromScaled (456939693725675889/500000000000000000:ℚ) (8765604726501,8767289052066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22576729115582,22662005558094), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22667567470439,22753610014524)⟩,⟨powerIntervalFromScaled (482559775448212689/1000000000000000000:ℚ) (3443872032973,3449229880945), powerIntervalFromScaled (254482707083225889/500000000000000000:ℚ) (3723023733807,3728392078101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29904601691894,30056645778339), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30027663186222,30180906762592)⟩,⟨powerIntervalFromScaled (1215347033079412689/1000000000000000000:ℚ) (13296358121322,13301891752867), powerIntervalFromScaled (625847544486625889/500000000000000000:ℚ) (13881255720326,13887905895989)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (199/256:ℚ) (5789358599298,5803958787692)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (26681250157629,26802749747373), powerIntervalFromScaled (216249011171/137053184000:ℚ) (26780606099102,26903021069500)⟩,⟨powerIntervalFromScaled (221482096808415213/250000000000000000:ℚ) (8376182399030,8378347118384), powerIntervalFromScaled (183370026706903463/200000000000000000:ℚ) (8807322233668,8808953581750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22667567470439,22753610014524), powerIntervalFromScaled (601666121897/411159552000:ℚ) (22758601743100,22845413746105)⟩,⟨powerIntervalFromScaled (121140029628665213/250000000000000000:ℚ) (3464777021112,3470136766319), powerIntervalFromScaled (102217880239003463/200000000000000000:ℚ) (3745775323174,3751143145558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30027663186222,30180906762592), powerIntervalFromScaled (342672542951/205579776000:ℚ) (30150996127138,30305444204734)⟩,⟨powerIntervalFromScaled (305142422523240213/250000000000000000:ℚ) (13379909362463,13385600222645), powerIntervalFromScaled (251418489411583463/200000000000000000:ℚ) (13968782694636,13975603095406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5789358599298,5803958787692), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (216249011171/137053184000:ℚ) (26780606099102,26903021069500), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26880160393228,27003494299159)⟩,⟨powerIntervalFromScaled (222184769399976307/250000000000000000:ℚ) (8415088032530,8417205923581), powerIntervalFromScaled (459899625015831919/500000000000000000:ℚ) (8848797945970,8850376338320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (601666121897/411159552000:ℚ) (22758601743100,22845413746105), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710)⟩,⟨powerIntervalFromScaled (121634660499926307/250000000000000000:ℚ) (3485493319299,3490854763140), powerIntervalFromScaled (256595750843381919/500000000000000000:ℚ) (3768335611039,3773702716909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (30150996127138,30305444204734), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30274600597072,30430258193966)⟩,⟨powerIntervalFromScaled (306444520100876307/250000000000000000:ℚ) (13463396604033,13469245334955), powerIntervalFromScaled (631237819756181919/500000000000000000:ℚ) (14056252619850,14063243936522)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (201/256:ℚ) (5916361739630,5930689113844)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26880160393228,27003494299159), powerIntervalFromScaled (216992607213/137053184000:ℚ) (26979913094533,27104169495321)⟩,⟨powerIntervalFromScaled (222882039660931491/250000000000000000:ℚ) (8453750899268,8455821994667), powerIntervalFromScaled (46136335350416549/50000000000000000:ℚ) (8890029978327,8891555445418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710), powerIntervalFromScaled (603896910023/411159552000:ℚ) (22941258274438,23029619286111)⟩,⟨powerIntervalFromScaled (122123829623681491/250000000000000000:ℚ) (3506019261219,3511382210973), powerIntervalFromScaled (25763584304366549/50000000000000000:ℚ) (3790702845739,3796069046783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30274600597072,30430258193966), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30398476678322,30555348819347)⟩,⟨powerIntervalFromScaled (307743044757031491/250000000000000000:ℚ) (13546817722046,13552824955300), powerIntervalFromScaled (63392231970546549/50000000000000000:ℚ) (14143663300566,14150826213072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5916361739630,5930689113844), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (216992607213/137053184000:ℚ) (26979913094533,27104169495321), powerIntervalFromScaled (108682202617/68526592000:ℚ) (27079864257464,27205046716874)⟩,⟨powerIntervalFromScaled (894295602731636767/1000000000000000000:ℚ) (8492169217358,8494193557978), powerIntervalFromScaled (92563247467106453/100000000000000000:ℚ) (8931016460282,8932489041260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (22941258274438,23029619286111), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23032880649195,23122021219986)⟩,⟨powerIntervalFromScaled (490430120722136767/1000000000000000000:ℚ) (3526353200168,3531717468939), powerIntervalFromScaled (51732992498226453/100000000000000000:ℚ) (3812875295101,3818240409241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30398476678322,30555348819347), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30522624453055,30680716169795)⟩,⟨powerIntervalFromScaled (1236151961110536767/1000000000000000000:ℚ) (13630170603711,13636336960401), powerIntervalFromScaled (127319941996316453/100000000000000000:ℚ) (14231012552563,14238347729997)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (203/256:ℚ) (6044852074174,6058890682605)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (27079864257464,27205046716874), powerIntervalFromScaled (43547240651/27410636800:ℚ) (27180013936389,27306126022623)⟩,⟨powerIntervalFromScaled (179408276471943351/200000000000000000:ℚ) (8530341219415,8532318854295), powerIntervalFromScaled (464258261682862449/500000000000000000:ℚ) (8971755535924,8973175278547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23032880649195,23122021219986), powerIntervalFromScaled (606127698149/411159552000:ℚ) (23124699173911,23214622679917)⟩,⟨powerIntervalFromScaled (98468604306563351/200000000000000000:ℚ) (3546493508901,3551858915559), powerIntervalFromScaled (259683094547562449/500000000000000000:ℚ) (3834851246292,3840215097629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30522624453055,30680716169795), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30647044003310,30806360334091)⟩,⟨powerIntervalFromScaled (248263480383763351/200000000000000000:ℚ) (13713453147319,13719779238089), powerIntervalFromScaled (639269977256262449/500000000000000000:ℚ) (14318298202708,14325806303348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6044852074174,6058890682605), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (43547240651/27410636800:ℚ) (27180013936389,27306126022623), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27280362185597,27407407471289)⟩,⟨powerIntervalFromScaled (17995309403065443/20000000000000000:ℚ) (8568265152494,8570196138782), powerIntervalFromScaled (465689411788186097/500000000000000000:ℚ) (9012245363817,9013612324400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (606127698149/411159552000:ℚ) (23124699173911,23214622679917), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389)⟩,⟨powerIntervalFromScaled (9884679878109443/20000000000000000:ℚ) (3566438579491,3571804948614), powerIntervalFromScaled (260690224643186097/500000000000000000:ℚ) (3856629005688,3861991424441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30647044003310,30806360334091), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30771735410995,30932281400875)⟩,⟨powerIntervalFromScaled (24929369536907443/20000000000000000:ℚ) (13796663262167,13803149687227), powerIntervalFromScaled (641933108267486097/500000000000000000:ℚ) (14405518088859,14413199760196)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (205/256:ℚ) (6174832108290,6188565826555)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27280362185597,27407407471289), powerIntervalFromScaled (218479799297/137053184000:ℚ) (27380909059303,27508891121508)⟩,⟨powerIntervalFromScaled (180493567772983841/200000000000000000:ℚ) (8605939278008,8607823680905), powerIntervalFromScaled (467109672961793731/500000000000000000:ℚ) (9052484116921,9053798360280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389), powerIntervalFromScaled (24334339451/16446382080:ℚ) (23308924904393,23400424427792)⟩,⟨powerIntervalFromScaled (99220602189083841/200000000000000000:ℚ) (3586186823196,3591553985012), powerIntervalFromScaled (261686338275993731/500000000000000000:ℚ) (3878206898733,3883567721181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30771735410995,30932281400875), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30896698757888,31058479458652)⟩,⟨powerIntervalFromScaled (250321032280943841/200000000000000000:ℚ) (13879798868453,13886446217606), powerIntervalFromScaled (644589089818993731/500000000000000000:ℚ) (14492670059781,14500525938542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6174832108290,6188565826555), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (218479799297/137053184000:ℚ) (27380909059303,27508891121508), powerIntervalFromScaled (109425798659/68526592000:ℚ) (27481654611640,27610577031836)⟩,⟨powerIntervalFromScaled (90514846137440759/100000000000000000:ℚ) (8643361871673,8645199764374), powerIntervalFromScaled (93703806116384499/100000000000000000:ℚ) (9092469982533,9093731581928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24334339451/16446382080:ℚ) (23308924904393,23400424427792), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23401332225520,23493624840422)⟩,⟨powerIntervalFromScaled (49795004588340759/100000000000000000:ℚ) (3605736670323,3611104460651), powerIntervalFromScaled (52534284202244499/100000000000000000:ℚ) (3899583269816,3904942338240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30896698757888,31058479458652), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31021934125638,31184954595786)⟩,⟨powerIntervalFromScaled (125672743123290759/100000000000000000:ℚ) (13962857897192,13969666749858), powerIntervalFromScaled (129447581755884499/100000000000000000:ℚ) (14579751975048,14587782687223)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (109425798659/68526592000:ℚ) (27481654611640,27610577031836), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27683741968363,27814555866625)⟩,⟨powerIntervalFromScaled (900349931426201519/1000000000000000000:ℚ) (8576408780661,8578329717901), powerIntervalFromScaled (950044000775646313/1000000000000000000:ℚ) (9277690626879,9278705048302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23401332225520,23493624840422), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071)⟩,⟨powerIntervalFromScaled (492317692814201519/1000000000000000000:ℚ) (3546226594036,3551591986706), powerIntervalFromScaled (536650919520246313/1000000000000000000:ℚ) (4022992553369,4028338183511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31021934125638,31184954595786), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31273221249666,31438736460897)⟩,⟨powerIntervalFromScaled (1254377882826001519/1000000000000000000:ℚ) (13924739909890,13931474554293), powerIntervalFromScaled (1312462060202846313/1000000000000000000:ℚ) (14876631954512,14885264402996)⟩⟩])

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27683741968363,27814555866625), powerIntervalFromScaled (110169394701/68526592000:ℚ) (27886624687303,28019344442444)⟩,⟨powerIntervalFromScaled (905518760110196973/1000000000000000000:ℚ) (8648535432528,8650366876743), powerIntervalFromScaled (14931447301217473/15625000000000000:ℚ) (9357355309417,9358261755276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23772925891011,23868424865809)⟩,⟨powerIntervalFromScaled (495818170002096973/1000000000000000000:ℚ) (3583174933491,3588541984681), powerIntervalFromScaled (16891270925450571/31250000000000000:ℚ) (4065503129258,4070842843361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31273221249666,31438736460897), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31525597433716,31693627700392)⟩,⟨powerIntervalFromScaled (1264466688240496973/1000000000000000000:ℚ) (14088648195964,14095703015857), powerIntervalFromScaled (20672514891761223/15625000000000000:ℚ) (15052125956860,15061118197100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (110169394701/68526592000:ℚ) (27886624687303,28019344442444), powerIntervalFromScaled (55270596361/34263296000:ℚ) (28090303198773,28224943224773)⟩,⟨powerIntervalFromScaled (910600047587543977/1000000000000000000:ℚ) (8719626561403,8721368940066), powerIntervalFromScaled (480546793080244557/500000000000000000:ℚ) (9435975980154,9436774897029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23772925891011,23868424865809), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609)⟩,⟨powerIntervalFromScaled (499230167958343977/1000000000000000000:ℚ) (3619305775114,3624673910747), powerIntervalFromScaled (272150870372044557/500000000000000000:ℚ) (4107175860590,4112509146093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31525597433716,31693627700392), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31779063326388,31949629016276)⟩,⟨powerIntervalFromScaled (1274497322228843977/1000000000000000000:ℚ) (14252209965847,14259587066022), powerIntervalFromScaled (666781082655394557/500000000000000000:ℚ) (15227305655704,15236660029753)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (28090303198773,28224943224773), powerIntervalFromScaled (110912990743/68526592000:ℚ) (28294777931865,28431352677790)⟩,⟨powerIntervalFromScaled (228898395826162943/250000000000000000:ℚ) (8789669137601,8791322938733), powerIntervalFromScaled (1510135389360967/1562500000000000:ℚ) (9513538723786,9514230623730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24147665314633,24246425261954)⟩,⟨powerIntervalFromScaled (125638369722362943/250000000000000000:ℚ) (3654607560906,3659976248005), powerIntervalFromScaled (53515030039787/97656250000000:ℚ) (4147998285753,4153324676004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31779063326388,31949629016276), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32033619574261,32206741108394)⟩,⟨powerIntervalFromScaled (321117399016537943/250000000000000000:ℚ) (14415409226267,14423110630197), powerIntervalFromScaled (1050019915821421/781250000000000:ℚ) (15402154376907,15411873141686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (110912990743/68526592000:ℚ) (28294777931865,28431352677790), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28500049314463,28638573264377)⟩,⟨powerIntervalFromScaled (460249579293796059/500000000000000000:ℚ) (8858650352922,8860216124159), powerIntervalFromScaled (485895795085182131/500000000000000000:ℚ) (9590029846065,9590615305694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24147665314633,24246425261954), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846)⟩,⟨powerIntervalFromScaled (252893948432196059/500000000000000000:ℚ) (3689069025370,3694437771091), powerIntervalFromScaled (275798473458632131/500000000000000000:ℚ) (4187958230675,4193277303957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32033619574261,32206741108394), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32289266821910,32464964674445)⟩,⟨powerIntervalFromScaled (647191661413596059/500000000000000000:ℚ) (14578230147053,14586257797323), powerIntervalFromScaled (677215365588582131/500000000000000000:ℚ) (15576655609217,15586740936923)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28500049314463,28638573264377), powerIntervalFromScaled (22331317357/13705318400:ℚ) (28706117773245,28846605446133)⟩,⟨powerIntervalFromScaled (925316566609004749/1000000000000000000:ℚ) (8926557618787,8928035966448), powerIntervalFromScaled (488504092448163263/500000000000000000:ℚ) (9665435871959,9665915531518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24525554143023,24627629970815)⟩,⟨powerIntervalFromScaled (508933217780904749/1000000000000000000:ℚ) (3722679192240,3728047542883), powerIntervalFromScaled (277555318682263263/500000000000000000:ℚ) (4227043805614,4232355184172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32289266821910,32464964674445), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32546005711915,32724300409996)⟩,⟨powerIntervalFromScaled (1304238317353704749/1000000000000000000:ℚ) (14740657058643,14749012817386), powerIntervalFromScaled (682388840641313263/500000000000000000:ℚ) (15750793001803,15761246980327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (22331317357/13705318400:ℚ) (28706117773245,28846605446133), powerIntervalFromScaled (56014192403/34263296000:ℚ) (28912983733697,29055449683376)⟩,⟨powerIntervalFromScaled (46502280117740249/50000000000000000:ℚ) (8993378564442,8994770152588), powerIntervalFromScaled (98213621112799097/100000000000000000:ℚ) (9739743543863,9740118106304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24525554143023,24627629970815), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932)⟩,⟨powerIntervalFromScaled (25599461966630249/50000000000000000:ℚ) (3755427371392,3760794911411), powerIntervalFromScaled (55853475958359097/100000000000000000:ℚ) (4265243402150,4270546751203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32546005711915,32724300409996), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32803836884876,32984749008496)⟩,⟨powerIntervalFromScaled (65701719811090249/50000000000000000:ℚ) (14902674449662,14911360098995), powerIntervalFromScaled (137506614363999097/100000000000000000:ℚ) (15924550361889,15935374995235)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (28912983733697,29055449683376), powerIntervalFromScaled (112400182827/68526592000:ℚ) (29120647620114,29265106435154)⟩,⟨powerIntervalFromScaled (233671515648304751/250000000000000000:ℚ) (9059101035263,9060406584755), powerIntervalFromScaled (493587724275483191/500000000000000000:ℚ) (9812939819904,9813210049948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24906596000783,25012042910815)⟩,⟨powerIntervalFromScaled (128738940244554751/250000000000000000:ℚ) (3787303155965,3792669506969), powerIntervalFromScaled (280934548058533191/500000000000000000:ℚ) (4302545690329,4307840717081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32803836884876,32984749008496), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33062760979429,33246311161291)⟩,⟨powerIntervalFromScaled (330942844427779751/250000000000000000:ℚ) (15064266964587,15073284207049), powerIntervalFromScaled (692647960582333191/500000000000000000:ℚ) (16097911652452,16109108861152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (112400182827/68526592000:ℚ) (29120647620114,29265106435154), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29329109855609,29475576159255)⟩,⟨powerIntervalFromScaled (93923774584353411/100000000000000000:ℚ) (9123713091118,9124933378665), powerIntervalFromScaled (992125678744892647/1000000000000000000:ℚ) (9885011872327,9885178595526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24906596000783,25012042910815), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640)⟩,⟨powerIntervalFromScaled (51783258391043411/100000000000000000:ℚ) (3818296419646,3823661239394), powerIntervalFromScaled (565113431383392647/1000000000000000000:ℚ) (4338939616005,4344226068642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33062760979429,33246311161291), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33322778632253,33508987557640)⟩,⟨powerIntervalFromScaled (133344908177503411/100000000000000000:ℚ) (15225419401497,15234769860488), powerIntervalFromScaled (1395466818583392647/1000000000000000000:ℚ) (16270860990008,16282432611550)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29329109855609,29475576159255), powerIntervalFromScaled (11351557689/6852659200:ℚ) (29748431060431,29898956349297)⟩,⟨powerIntervalFromScaled (115893485422290439/125000000000000000:ℚ) (8952415285074,8953860145562), powerIntervalFromScaled (50909819442913587/50000000000000000:ℚ) (10266929096003,10267324097720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662)⟩,⟨powerIntervalFromScaled (63008367757315439/125000000000000000:ℚ) (3670720179932,3676088953157), powerIntervalFromScaled (29388469039738587/50000000000000000:ℚ) (4595770443695,4600983944694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33322778632253,33508987557640), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33846097149754,34037685827660)⟩,⟨powerIntervalFromScaled (165814345130340439/125000000000000000:ℚ) (15109894634894,15119005967277), powerIntervalFromScaled (71603466834728587/50000000000000000:ℚ) (16898061171200,16911012966059)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (29748431060431,29898956349297), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30170950709723,30325593890820)⟩,⟨powerIntervalFromScaled (187093351597471129/200000000000000000:ℚ) (9070172835285,9071463821968), powerIntervalFromScaled (1027812786087256849/1000000000000000000:ℚ) (10408888251290,10409497475904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916)⟩,⟨powerIntervalFromScaled (101806302246171129/200000000000000000:ℚ) (3723731086630,3729099417746), powerIntervalFromScaled (593967074796856849/1000000000000000000:ℚ) (4666838034830,4672027601913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33846097149754,34037685827660), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34373797492258,34570849291351)⟩,⟨powerIntervalFromScaled (269046673383931129/200000000000000000:ℚ) (15422379225293,15432140327422), powerIntervalFromScaled (1452338326140356849/1000000000000000000:ℚ) (17248582867737,17262320922720)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30170950709723,30325593890820), powerIntervalFromScaled (57501384487/34263296000:ℚ) (30596672146602,30755492401424)⟩,⟨powerIntervalFromScaled (943426430162388091/1000000000000000000:ℚ) (9183300539865,9184441605138), powerIntervalFromScaled (1037069915204357179/1000000000000000000:ℚ) (10546123308891,10546942320060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26265124432591,26382809051832)⟩,⟨powerIntervalFromScaled (513633233158488091/1000000000000000000:ℚ) (3773081835823,3778448765837), powerIntervalFromScaled (599801580245157179/1000000000000000000:ℚ) (4734055542131,4739221019664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34373797492258,34570849291351), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34905884684210,35108483388951)⟩,⟨powerIntervalFromScaled (1363711108415888091/1000000000000000000:ℚ) (15732814547487,15743230334453), powerIntervalFromScaled (1472369013957057179/1000000000000000000:ℚ) (17597205493793,17611735892179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (57501384487/34263296000:ℚ) (30596672146602,30755492401424), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31025598695955,31188655479214)⟩,⟨powerIntervalFromScaled (475512687164542527/500000000000000000:ℚ) (9291714489962,9292709975791), powerIntervalFromScaled (261491526647194357/250000000000000000:ℚ) (10678540598137,10679564507717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26265124432591,26382809051832), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641)⟩,⟨powerIntervalFromScaled (258935301463992527/500000000000000000:ℚ) (3818706549958,3824071346977), powerIntervalFromScaled (151317812332869357/250000000000000000:ℚ) (4797345445024,4802486968454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34905884684210,35108483388951), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35442363720025,35650593528567)⟩,⟨powerIntervalFromScaled (690973314044942527/500000000000000000:ℚ) (16041086899978,16052161682612), powerIntervalFromScaled (373039977881019357/250000000000000000:ℚ) (17943808096763,17959136270708)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31025598695955,31188655479214), powerIntervalFromScaled (58244980529/34263296000:ℚ) (31457733664661,31625086703042)⟩,⟨powerIntervalFromScaled (95826208938648831/100000000000000000:ℚ) (9395334069568,9396188691739), powerIntervalFromScaled (263624929383547973/250000000000000000:ℚ) (10806049678642,10807273162155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27058846551964,27183834136658)⟩,⟨powerIntervalFromScaled (52174213984478831/100000000000000000:ℚ) (3860543659401,3865905801596), powerIntervalFromScaled (152593615223947973/250000000000000000:ℚ) (4856634340403,4861752319517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35442363720025,35650593528567), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35983239564477,36197185086592)⟩,⟨powerIntervalFromScaled (139993859179348831/100000000000000000:ℚ) (16347084805352,16358822297493), powerIntervalFromScaled (377927388972297973/250000000000000000:ℚ) (18288271943231,18304402680745)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (58244980529/34263296000:ℚ) (31457733664661,31625086703042), powerIntervalFromScaled (1172335571/685265920:ℚ) (31893080341801,32064789632724)⟩,⟨powerIntervalFromScaled (965135097928106231/1000000000000000000:ℚ) (9494081922527,9494800754753), powerIntervalFromScaled (212533826276364949/200000000000000000:ℚ) (10928563305636,10929980617869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27058846551964,27183834136658), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556)⟩,⟨powerIntervalFromScaled (525246386658406231/1000000000000000000:ℚ) (3898535860008,3903895018366), powerIntervalFromScaled (123021923913004949/200000000000000000:ℚ) (4911852896062,4916947998030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35983239564477,36197185086592), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36528517153079,36748263408108)⟩,⟨powerIntervalFromScaled (1417685687909706231/1000000000000000000:ℚ) (16650698955385,16663102281203), powerIntervalFromScaled (306203301784044949/200000000000000000:ℚ) (18630480465118,18647417917100)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (31893080341801,32064789632724), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (466964017089937231/500000000000000000:ℚ) (9048354793605,9049674458849), powerIntervalFromScaled (557549225638883809/500000000000000000:ℚ) (11725099488665,11727825022957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (245333498752637231/500000000000000000:ℚ) (3528845228935,3534209647575), powerIntervalFromScaled (330329472789133809/500000000000000000:ℚ) (5452974747512,5457799276988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36528517153079,36748263408108), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (698735857653837231/500000000000000000:ℚ) (16305021650865,16316667544919), powerIntervalFromScaled (803043066274283809/500000000000000000:ℚ) (19979893960136,20000100618321)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T14Pack4Fast.wy smallRowParametersB6T14Pack4Fast.wz smallRowParametersB6T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6245619273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5461459273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-11227/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6969149273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4613173273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-21761/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7121636273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3201116273129/8000000000000:ℚ)):ℝ)*|v|^p+(((122673/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB6T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
