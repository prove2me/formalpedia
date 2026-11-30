-- Prove2me | solution 1 for Hlawka310.small_row_band_0_packet_19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:47:15.843142+00:00
-- url     : https://prove2.me/submissions/d248a074-57fd-42a6-aada-bc2e97b6a2d3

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

def smallRowParametersB0T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9567987273129/8000000000000:ℚ),(4571939273129/8000000000000:ℚ),(-350269/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8311140491482,8318430242661), powerIntervalFromScaled (1262888051/1606092000:ℚ) (6021494006286,6035987254379)⟩,⟨powerIntervalFromScaled (301074700314187231/500000000000000000:ℚ) (4729350748400,4734767889824), powerIntervalFromScaled (1108734513310916861/1000000000000000000:ℚ) (11643213442270,11645926022227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (134876767/377904000:ℚ) (1137345567772,1149123967554)⟩,⟨powerIntervalFromScaled (56867278388487231/500000000000000000:ℚ) (403940511154,405927148543), powerIntervalFromScaled (470925735399916861/1000000000000000000:ℚ) (3290148377583,3295744786679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4529391799277,4546425010387), powerIntervalFromScaled (298356143/535364000:ℚ) (2912333328368,2929410420185)⟩,⟨powerIntervalFromScaled (145616666418287231/500000000000000000:ℚ) (1618518937114,1623031318844), powerIntervalFromScaled (731533990083516861/1000000000000000000:ℚ) (6303536569837,6307985348668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (6021494006286,6035987254379), powerIntervalFromScaled (527248807/803046000:ℚ) (4115765620660,4133118750051)⟩,⟨powerIntervalFromScaled (687331209158808391/1000000000000000000:ℚ) (5749447260523,5754314343058), powerIntervalFromScaled (111672206718427577/100000000000000000:ℚ) (11767057984207,11769990093456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134876767/377904000:ℚ) (1137345567772,1149123967554), powerIntervalFromScaled (273875517/1070728000:ℚ) (563137238379,570867746188)⟩,⟨powerIntervalFromScaled (332068370930708391/1000000000000000000:ℚ) (1964448339559,1969341890384), powerIntervalFromScaled (62803573850177577/100000000000000000:ℚ) (5032530704882,5037816536778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2912333328368,2929410420185), powerIntervalFromScaled (28611583/66920500:ℚ) (1664843892805,1679050236410)⟩,⟨powerIntervalFromScaled (442239036373308391/1000000000000000000:ℚ) (2998626321685,3004152946214), powerIntervalFromScaled (80606438376487577/100000000000000000:ℚ) (7274177433735,7277717568160)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (4115765620660,4133118750051), powerIntervalFromScaled (846107177/1606092000:ℚ) (2586377810828,2603007480006)⟩,⟨powerIntervalFromScaled (769990579182633111/1000000000000000000:ℚ) (6798777769994,6802789434085), powerIntervalFromScaled (561346747049265257/500000000000000000:ℚ) (11859917901912,11863015929231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (563137238379,570867746188), powerIntervalFromScaled (198720233/1284873600:ℚ) (194802868975,198473044605)⟩,⟨powerIntervalFromScaled (530833084997333111/1000000000000000000:ℚ) (3926319112844,3931934878482), powerIntervalFromScaled (383234196856115257/500000000000000000:ℚ) (6752918576042,6756973095585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1664843892805,1679050236410), powerIntervalFromScaled (31885837/107072800:ℚ) (776190595625,785650135746)⟩,⟨powerIntervalFromScaled (588971857662333111/1000000000000000000:ℚ) (4577367219042,4582839122501), powerIntervalFromScaled (438643321367215257/500000000000000000:ℚ) (8242634620975,8245070408591)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2586377810828,2603007480006), powerIntervalFromScaled (31885837/80304600:ℚ) (1424259453431,1437475782489)⟩,⟨powerIntervalFromScaled (424918436165060337/500000000000000000:ℚ) (7864766652166,7867655205436), powerIntervalFromScaled (281691181280632311/250000000000000000:ℚ) (11923362836839,11926574866642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198720233/1284873600:ℚ) (194802868975,198473044605), powerIntervalFromScaled (85987307/1606092000:ℚ) (20772123201,21389185676)⟩,⟨powerIntervalFromScaled (354744069653560337/500000000000000000:ℚ) (6025132953592,6029801642347), powerIntervalFromScaled (221577820395607311/250000000000000000:ℚ) (8368109640907,8370389171647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (776190595625,785650135746), powerIntervalFromScaled (44982853/267682000:ℚ) (232088016870,236264482517)⟩,⟨powerIntervalFromScaled (365309864337010337/500000000000000000:ℚ) (6291910490698,6296368834635), powerIntervalFromScaled (236257247674132311/250000000000000000:ℚ) (9199248213091,9200422114426)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1424259453431,1437475782489), powerIntervalFromScaled (429326303/1606092000:ℚ) (618024987034,626232875861)⟩,⟨powerIntervalFromScaled (231612376286660241/250000000000000000:ℚ) (8933519480356,8935059858666), powerIntervalFromScaled (564537523027799861/500000000000000000:ℚ) (11959414611791,11962691652959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (20772123201,21389185676), powerIntervalFromScaled (101900903/2141456000:ℚ) (16197923017,16698776109)⟩,⟨powerIntervalFromScaled (215744282208085241/250000000000000000:ℚ) (8044938999168,8047615046159), powerIntervalFromScaled (493733193187149861/500000000000000000:ℚ) (9815533338992,9815812741694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (232088016870,236264482517), powerIntervalFromScaled (20502227/535364000:ℚ) (10243549092,10583247058)⟩,⟨powerIntervalFromScaled (216417840338110241/250000000000000000:ℚ) (8082043233544,8084674747835), powerIntervalFromScaled (504476958029199861/500000000000000000:ℚ) (10132254365132,10132458202886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (618024987034,626232875861), powerIntervalFromScaled (110467933/803046000:ℚ) (152133952246,155181944614)⟩,⟨powerIntervalFromScaled (999137659403432831/1000000000000000000:ℚ) (9987272824303,9987292269476), powerIntervalFromScaled (282450264755687333/250000000000000000:ℚ) (11970751022902,11974048541244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101900903/2141456000:ℚ) (16197923017,16698776109), powerIntervalFromScaled (477677323/3212184000:ℚ) (179318535215,182768707465)⟩,⟨powerIntervalFromScaled (965647393432332831/1000000000000000000:ℚ) (9497063052682,9497812313464), powerIntervalFromScaled (266389494783737333/250000000000000000:ℚ) (10981123965345,10982697731562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (10243549092,10583247058), powerIntervalFromScaled (12240313/133841000:ℚ) (64289355164,65845641970)⟩,⟨powerIntervalFromScaled (977339699981832831/1000000000000000000:ℚ) (9667302792958,9667802882976), powerIntervalFromScaled (267059024035612333/250000000000000000:ℚ) (11021827831002,11023469879304)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (152133952246,155181944614), powerIntervalFromScaled (46696259/642436800:ℚ) (39597069195,40648874551)⟩,⟨powerIntervalFromScaled (535146379562035161/500000000000000000:ℚ) (11053119264904,11054813962413), powerIntervalFromScaled (1110230338763869033/1000000000000000000:ℚ) (11666373675753,11669127157043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (179318535215,182768707465), powerIntervalFromScaled (853453743/4282912000:ℚ) (332521832013,337929228022)⟩,⟨powerIntervalFromScaled (516270064701185161/500000000000000000:ℚ) (10483297387770,10484055021151), powerIntervalFromScaled (1076780290780969033/1000000000000000000:ℚ) (11152011544801,11153873524307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (64289355164,65845641970), powerIntervalFromScaled (167385983/1070728000:ℚ) (199261890597,202994301895)⟩,⟨powerIntervalFromScaled (523016811007535161/500000000000000000:ℚ) (10685847756624,10686933169484), powerIntervalFromScaled (1088283208786069033/1000000000000000000:ℚ) (11328050194184,11330213273836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (46696259/642436800:ℚ) (39597069195,40648874551), powerIntervalFromScaled (12545429/1606092000:ℚ) (357790541,375579351)⟩,⟨powerIntervalFromScaled (1094191235410533071/1000000000000000000:ℚ) (11418809552466,11421129512251), powerIntervalFromScaled (223547482061791027/200000000000000000:ℚ) (11782830722851,11785790935141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (332521832013,337929228022), powerIntervalFromScaled (1605006583/6424368000:ℚ) (535838507471,543322207358)⟩,⟨powerIntervalFromScaled (1039823235620633071/1000000000000000000:ℚ) (10592469057357,10593402620683), powerIntervalFromScaled (216084067930511027/200000000000000000:ℚ) (11207622302693,11209578942614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (199261890597,202994301895), powerIntervalFromScaled (118424731/535364000:ℚ) (414489699376,420790387039)⟩,⟨powerIntervalFromScaled (1052076417652533071/1000000000000000000:ℚ) (10776959150180,10778193931898), powerIntervalFromScaled (218749266758831027/200000000000000000:ℚ) (11411966849860,11414274943162)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (12545429/1606092000:ℚ) (357790541,375579351), powerIntervalFromScaled (12240313/100380750:ℚ) (117966801406,120475401717)⟩,⟨powerIntervalFromScaled (275332611422478823/250000000000000000:ℚ) (11528792636936,11531304187615), powerIntervalFromScaled (563863778967662769/500000000000000000:ℚ) (11938383262919,11941622358432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (535838507471,543322207358), powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965)⟩,⟨powerIntervalFromScaled (250613480891278823/250000000000000000:ℚ) (10036190228448,10036245741752), powerIntervalFromScaled (537053074626562769/500000000000000000:ℚ) (11111214127878,11113006932534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (414489699376,420790387039), powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965)⟩,⟨powerIntervalFromScaled (250613480891278823/250000000000000000:ℚ) (10036190228448,10036245741752), powerIntervalFromScaled (543120515031312769/500000000000000000:ℚ) (11296732362035,11298841566299)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (117966801406,120475401717), powerIntervalFromScaled (600080453/3212184000:ℚ) (290183776760,295093088702)⟩,⟨powerIntervalFromScaled (5490903455649/5000000000000:ℚ) (11480227316960,11482654067359), powerIntervalFromScaled (1119231715201129879/1000000000000000000:ℚ) (11806056194100,11809057847261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965), powerIntervalFromScaled (5158968977/12848736000:ℚ) (1458183893902,1471550843215)⟩,⟨powerIntervalFromScaled (1961069831357/2000000000000:ℚ) (9713994536769,9714425483416), powerIntervalFromScaled (1021259758816529879/1000000000000000000:ℚ) (10314927537535,10315417267817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965), powerIntervalFromScaled (445239899/1070728000:ℚ) (1570039114778,1583876528642)⟩,⟨powerIntervalFromScaled (4846511735679/5000000000000:ℚ) (9550174235506,9550846256397), powerIntervalFromScaled (1021259758816529879/1000000000000000000:ℚ) (10314927537535,10315417267817)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (600080453/3212184000:ℚ) (290183776760,295093088702), powerIntervalFromScaled (80847089/321218400:ℚ) (544280759767,551841481086)⟩,⟨powerIntervalFromScaled (1075752958636667081/1000000000000000000:ℚ) (11136332604428,11138167972076), powerIntervalFromScaled (278245909115596177/250000000000000000:ℚ) (11709042328465,11711871347806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5158968977/12848736000:ℚ) (1458183893902,1471550843215), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1872831243134,1887758869722)⟩,⟨powerIntervalFromScaled (942161219773067081/1000000000000000000:ℚ) (9158068814924,9159300284349), powerIntervalFromScaled (249045906187046177/250000000000000000:ℚ) (9943714257349,9943800065765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (445239899/1070728000:ℚ) (1570039114778,1583876528642), powerIntervalFromScaled (257351689/535364000:ℚ) (2131877676070,2147551084443)⟩,⟨powerIntervalFromScaled (916181998300967081/1000000000000000000:ℚ) (8787752719072,8789489026974), powerIntervalFromScaled (246249525665146177/250000000000000000:ℚ) (9779336520528,9779670130797)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (544280759767,551841481086), powerIntervalFromScaled (1016861327/3212184000:ℚ) (883025767887,893241236145)⟩,⟨powerIntervalFromScaled (210476670706328973/200000000000000000:ℚ) (10781593668083,10782836079331), powerIntervalFromScaled (1106796467666866929/1000000000000000000:ℚ) (11613228221953,11615887952534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1872831243134,1887758869722), powerIntervalFromScaled (126632801/251936000:ℚ) (2342341025312,2358509148365)⟩,⟨powerIntervalFromScaled (181171312461928973/200000000000000000:ℚ) (8641945968475,8643874566412), powerIntervalFromScaled (973941419330166929/1000000000000000000:ℚ) (9617723364713,9618296497425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2131877676070,2147551084443), powerIntervalFromScaled (584166857/1070728000:ℚ) (2784645147695,2801568737967)⟩,⟨powerIntervalFromScaled (172310120669888973/200000000000000000:ℚ) (8025315593097,8028015086637), powerIntervalFromScaled (948036776036566929/1000000000000000000:ℚ) (9242502110158,9243615240268)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (1016861327/3212184000:ℚ) (883025767887,893241236145), powerIntervalFromScaled (306312941/803046000:ℚ) (1308599003441,1321272317499)⟩,⟨powerIntervalFromScaled (1028540623947630967/1000000000000000000:ℚ) (10423500840484,10424162849733), powerIntervalFromScaled (550372185503364839/500000000000000000:ℚ) (11519751099107,11522246838475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126632801/251936000:ℚ) (2342341025312,2358509148365), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2867357881683,2884383997688)⟩,⟨powerIntervalFromScaled (872229455928730967/1000000000000000000:ℚ) (8172589346979,8175111097856), powerIntervalFromScaled (477406422632114839/500000000000000000:ℚ) (9340185817591,9341160568409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (584166857/1070728000:ℚ) (2784645147695,2801568737967), powerIntervalFromScaled (10212974/16730125:ℚ) (3529619705391,3547083278525)⟩,⟨powerIntervalFromScaled (805959527845030967/1000000000000000000:ℚ) (7272780627838,7276322218773), powerIntervalFromScaled (455291216512964839/500000000000000000:ℚ) (8708582898483,8710424077844)⟩⟩]))

private theorem firstRLLChecked : firstRLL.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1308599003441,1321272317499), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1822808997981,1837573673175)⟩,⟨powerIntervalFromScaled (251111215311462667/250000000000000000:ℚ) (10065583257084,10065684004562), powerIntervalFromScaled (1094863659849432421/1000000000000000000:ℚ) (11429154117969,11431492029037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2867357881683,2884383997688), powerIntervalFromScaled (310303069/513949440:ℚ) (3448470947970,3465915057527)⟩,⟨powerIntervalFromScaled (210402680702662667/250000000000000000:ℚ) (7752646029681,7755663652296), powerIntervalFromScaled (938987772025232421/1000000000000000000:ℚ) (9112569611419,9113864359171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3529619705391,3547083278525), powerIntervalFromScaled (144618763/214145600:ℚ) (4367950193095,4385130503299)⟩,⟨powerIntervalFromScaled (187422294558362667/250000000000000000:ℚ) (6535832006911,6540082882928), powerIntervalFromScaled (872761589654432421/1000000000000000000:ℚ) (8179950658306,8182463417964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1822808997981,1837573673175), powerIntervalFromScaled (821016319/1606092000:ℚ) (2427206307469,2443548021259)⟩,⟨powerIntervalFromScaled (490117542929069251/500000000000000000:ℚ) (9709610033544,9710047487575), powerIntervalFromScaled (1089174836023067169/1000000000000000000:ℚ) (11341732484239,11343919142942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3448470947970,3465915057527), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4086223126953,4103591796283)⟩,⟨powerIntervalFromScaled (407115354177869251/500000000000000000:ℚ) (7383227939390,7386653103873), powerIntervalFromScaled (926608641024167169/1000000000000000000:ℚ) (8935784797951,8937322102568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4367950193095,4385130503299), powerIntervalFromScaled (396278647/535364000:ℚ) (5300681144133,5316651153796)⟩,⟨powerIntervalFromScaled (346462386302219251/500000000000000000:ℚ) (5818651149501,5823470291749), powerIntervalFromScaled (834660716511667169/1000000000000000000:ℚ) (7658324613968,7661448899777)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2427206307469,2443548021259), powerIntervalFromScaled (74016923/128487360:ℚ) (3123151201169,3140424118122)⟩,⟨powerIntervalFromScaled (478005060190550139/500000000000000000:ℚ) (9357480127325,9358430215950), powerIntervalFromScaled (21673806339659597/20000000000000000:ℚ) (11257655079838,11259697247090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4086223126953,4103591796283), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4781118181022,4797868012005)⟩,⟨powerIntervalFromScaled (395132865496400139/500000000000000000:ℚ) (7064699555563,7068453501170), powerIntervalFromScaled (18355772700691597/20000000000000000:ℚ) (8810510892472,8812216852057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5300681144133,5316651153796), powerIntervalFromScaled (862020773/1070728000:ℚ) (6328771072698,6342507664871)⟩,⟨powerIntervalFromScaled (317900882853100139/500000000000000000:ℚ) (5124664170470,5129904488961), powerIntervalFromScaled (15926856666331597/20000000000000000:ℚ) (7145043448858,7148716494930)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (3123151201169,3140424118122), powerIntervalFromScaled (257351689/401523000:ℚ) (3911857410812,3929296941591)⟩,⟨powerIntervalFromScaled (931845241672030453/1000000000000000000:ℚ) (9010431669693,9011867200661), powerIntervalFromScaled (269604468359964759/250000000000000000:ℚ) (11177018667174,11178923161206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4781118181022,4797868012005), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5533626283629,5549166916542)⟩,⟨powerIntervalFromScaled (769858244176930453/1000000000000000000:ℚ) (6797052945935,6801066230447), powerIntervalFromScaled (228155293863639759/250000000000000000:ℚ) (8737381032296,8739184191154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6328771072698,6342507664871), powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846)⟩,⟨powerIntervalFromScaled (578425257446530453/1000000000000000000:ℚ) (4456887302808,4462397148727), powerIntervalFromScaled (189463971571739759/250000000000000000:ℚ) (6641205627728,6645362545820)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3911857410812,3929296941591), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4794422125318,4811155204105)⟩,⟨powerIntervalFromScaled (226950125616892689/250000000000000000:ℚ) (8669336418221,8671229178236), powerIntervalFromScaled (134170298817304369/125000000000000000:ℚ) (11099875694854,11101649315173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5533626283629,5549166916542), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6344188449370,6357885189518)⟩,⟨powerIntervalFromScaled (188281875981567689/250000000000000000:ℚ) (6580129857706,6584341548654), powerIntervalFromScaled (113898187907091869/125000000000000000:ℚ) (8717098336314,8718928288357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8674511469479,8680359323897)⟩,⟨powerIntervalFromScaled (130220022622092689/250000000000000000:ℚ) (3818132326031,3823756688213), powerIntervalFromScaled (89904688093629369/125000000000000000:ℚ) (6147751299389,6152325501616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4794422125318,4811155204105), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5771847493745,5786901053569)⟩,⟨powerIntervalFromScaled (441962715208524981/500000000000000000:ℚ) (8334878269780,8337199465746), powerIntervalFromScaled (534263430240589663/500000000000000000:ℚ) (11026249980883,11027899461387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6344188449370,6357885189518), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7213220127995,7224396264830)⟩,⟨powerIntervalFromScaled (370087954645474981/500000000000000000:ℚ) (6413771618976,6418128085044), powerIntervalFromScaled (456775114037989663/500000000000000000:ℚ) (8750514477908,8752300249296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8674511469479,8680359323897), powerIntervalFromScaled (107041121/107072800:ℚ) (9993758292091,9993787864458)⟩,⟨powerIntervalFromScaled (231618374664074981/500000000000000000:ℚ) (3211157293829,3216738849044), powerIntervalFromScaled (340258963032539663/500000000000000000:ℚ) (5665514624324,5670438141120)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5771847493745,5786901053569), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6845056589800,6857364684673)⟩,⟨powerIntervalFromScaled (430130956219634743/500000000000000000:ℚ) (8007601547574,8010322143390), powerIntervalFromScaled (531956491071511233/500000000000000000:ℚ) (10956146187309,10957678166991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7213220127995,7224396264830), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8141114161890,8149053033250)⟩,⟨powerIntervalFromScaled (365546538790784743/500000000000000000:ℚ) (6297928902470,6302382298982), powerIntervalFromScaled (459887859359011233/500000000000000000:ℚ) (8838684386291,8840352651855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993758292091,9993787864458), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11404432941101,11411572016743)⟩,⟨powerIntervalFromScaled (202420589616134743/500000000000000000:ℚ) (2631948496826,2637325154525), powerIntervalFromScaled (320860951154211233/500000000000000000:ℚ) (5195259830903,5200463560356)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6845056589800,6857364684673), powerIntervalFromScaled (144618763/160609200:ℚ) (8014905603972,8023315487074)⟩,⟨powerIntervalFromScaled (836846077172383653/1000000000000000000:ℚ) (7687942894792,7691033876867), powerIntervalFromScaled (1059521542920166889/1000000000000000000:ℚ) (10889555849839,10890976854647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8141114161890,8149053033250), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9128243250162,9132190092707)⟩,⟨powerIntervalFromScaled (725958616609083653/1000000000000000000:ℚ) (6232745859021,6237252369673), powerIntervalFromScaled (929915785711166889/1000000000000000000:ℚ) (8982904292093,8984377464233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11404432941101,11411572016743), powerIntervalFromScaled (151167271/133841000:ℚ) (12912908098531,12928637128121)⟩,⟨powerIntervalFromScaled (346313913067683653/1000000000000000000:ℚ) (2090113694533,2095121663224), powerIntervalFromScaled (603583907790066889/1000000000000000000:ℚ) (4745992098326,4751402785823)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (8014905603972,8023315487074), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9282193374091,9285470752418)⟩,⟨powerIntervalFromScaled (81370958301182423/100000000000000000:ℚ) (7376253373206,7379685964865), powerIntervalFromScaled (10553526722225279/10000000000000000:ℚ) (10826461374320,10827777806371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9128243250162,9132190092707), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174125642576,10174962024128)⟩,⟨powerIntervalFromScaled (72476045584082423/100000000000000000:ℚ) (6217566469575,6222085200002), powerIntervalFromScaled (9440189076035279/10000000000000000:ℚ) (9184737252916,9185931472500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12912908098531,12928637128121), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14519794070978,14545601902899)⟩,⟨powerIntervalFromScaled (28769646796372423/100000000000000000:ℚ) (1589587014618,1594062691780), powerIntervalFromScaled (5655524227666279/10000000000000000:ℚ) (4311245995276,4316795048585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9282193374091,9285470752418), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10644502609446,10647668982407)⟩,⟨powerIntervalFromScaled (395281947995186829/500000000000000000:ℚ) (7068634681313,7072384696952), powerIntervalFromScaled (1051406015498091609/1000000000000000000:ℚ) (10766838773082,10768056904854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174125642576,10174962024128), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11275163093856,11281608812492)⟩,⟨powerIntervalFromScaled (363584956490936829/500000000000000000:ℚ) (6248103793816,6252597883487), powerIntervalFromScaled (962212788649591609/1000000000000000000:ℚ) (9447240984787,9448062289951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14519794070978,14545601902899), powerIntervalFromScaled (674132563/535364000:ℚ) (16225642281469,16263082252077)⟩,⟨powerIntervalFromScaled (114511284511686829/500000000000000000:ℚ) (1135163494458,1138945807233), powerIntervalFromScaled (527645945809391609/1000000000000000000:ℚ) (3891569569218,3897188598968)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10644502609446,10647668982407), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12101043640863,12112037913046)⟩,⟨powerIntervalFromScaled (767284719650583139/1000000000000000000:ℚ) (6763538303051,6767582940655), powerIntervalFromScaled (1047997494339355417/1000000000000000000:ℚ) (10715431125578,10716564907553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11275163093856,11281608812492), powerIntervalFromScaled (950273073/856582400:ℚ) (12435592449715,12448507155650)⟩,⟨powerIntervalFromScaled (733637795390183139/1000000000000000000:ℚ) (6330315599561,6334742222008), powerIntervalFromScaled (984931445898355417/1000000000000000000:ℚ) (9778359612648,9778694683082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16225642281469,16263082252077), powerIntervalFromScaled (283545721/214145600:ℚ) (18030977801339,18081664972577)⟩,⟨powerIntervalFromScaled (170322013697483139/1000000000000000000:ℚ) (733177706781,736112410828), powerIntervalFromScaled (489883527137055417/1000000000000000000:ℚ) (3487530353228,3493151349549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12101043640863,12112037913046), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (74421570074944531/100000000000000000:ℚ) (6465513635774,6469825771073), powerIntervalFromScaled (522637817956962769/500000000000000000:ℚ) (10674436645767,10675503434893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12435592449715,12448507155650), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (74421570074944531/100000000000000000:ℚ) (6465513635774,6469825771073), powerIntervalFromScaled (505910377514362769/500000000000000000:ℚ) (10174717119436,10174986966243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18030977801339,18081664972577), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (226141109933162769/500000000000000000:ℚ) (3099693895284,3105249417987)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8311140491482,8318430242661), powerIntervalFromScaled (747879557/803046000:ℚ) (8605626918517,8611753727687)⟩,⟨powerIntervalFromScaled (554222560103383139/1000000000000000000:ℚ) (4184360149295,4189937239083), powerIntervalFromScaled (430587686384462769/500000000000000000:ℚ) (8020156457859,8022862103508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (3224389291/6424368000:ℚ) (2335081248722,2351233851342)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (117561692567212769/500000000000000000:ℚ) (1180083901001,1183945638949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4529391799277,4546425010387), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5161301982160,5177505875220)⟩,⟨powerIntervalFromScaled (176047690882883139/1000000000000000000:ℚ) (769851006884,772874829823), powerIntervalFromScaled (258875293761112769/500000000000000000:ℚ) (3784317385595,3789943479586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8605626918517,8611753727687), powerIntervalFromScaled (25337329/26768200:ℚ) (8905512288294,8910405951498)⟩,⟨powerIntervalFromScaled (34743935010532423/100000000000000000:ℚ) (2100148276618,2105164873830), powerIntervalFromScaled (615285948056991609/1000000000000000000:ℚ) (4882446255447,4887800687193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3224389291/6424368000:ℚ) (2335081248722,2351233851342), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2786691465333,2803617731338)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27961521687417577/100000000000000000:ℚ) (1524117070385,1528506689509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5161301982160,5177505875220), powerIntervalFromScaled (829583349/1070728000:ℚ) (5836757213915,5851669913883)⟩,⟨powerIntervalFromScaled (300685646962423/100000000000000000:ℚ) (1893276229,1918251056), powerIntervalFromScaled (309412344295491609/1000000000000000000:ℚ) (1769850205941,1774541985156)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8905512288294,8910405951498), powerIntervalFromScaled (49037531/50190375:ℚ) (9521518319606,9523731123477)⟩,⟨powerIntervalFromScaled (6021812926867689/250000000000000000:ℚ) (40851664016,41196638207), powerIntervalFromScaled (441020314247866889/1000000000000000000:ℚ) (2986435662817,2991958453030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2786691465333,2803617731338), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (127929141149733111/1000000000000000000:ℚ) (480525962992,482761105375), powerIntervalFromScaled (146948707647157311/250000000000000000:ℚ) (4563870031091,4569346428633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5836757213915,5851669913883), powerIntervalFromScaled (461763727/535364000:ℚ) (7319409960601,7330242903925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70697063932607311/250000000000000000:ℚ) (1549717357310,1554141129763)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9521518319606,9523731123477), powerIntervalFromScaled (265613603/267682000:ℚ) (9837657873648,9838421017888)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29798773836389759/250000000000000000:ℚ) (432893860029,434976857073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4395943696425,4413100496191)⟩,⟨powerIntervalFromScaled (105834239206035241/250000000000000000:ℚ) (2811368014699,2816827189776), powerIntervalFromScaled (301825043362499861/500000000000000000:ℚ) (4746760278099,4752170665522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7319409960601,7330242903925), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8127127921783,8135119447731)⟩,⟨powerIntervalFromScaled (12783765417535241/250000000000000000:ℚ) (124114627141,124950260280), powerIntervalFromScaled (126693235873299861/500000000000000000:ℚ) (1317864529840,1321953949745)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9837657873648,9838421017888), powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997765853380,9997776440578)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (23512162325580749/500000000000000000:ℚ) (109671862276,110431140181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4395943696425,4413100496191), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4701702788548,4718548956662)⟩,⟨powerIntervalFromScaled (512069368512632831/1000000000000000000:ℚ) (3723179195868,3728807245568), powerIntervalFromScaled (295597871186730749/500000000000000000:ℚ) (4602903984395,4608367218758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8127127921783,8135119447731), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8547692821432,8554052226287)⟩,⟨powerIntervalFromScaled (128519041550132831/1000000000000000000:ℚ) (483800460226,486045787300), powerIntervalFromScaled (109038659918830749/500000000000000000:ℚ) (1055998060648,1059633700785)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997765853380,9997776440578), powerIntervalFromScaled (42987789/42829120:ℚ) (10077957220904,10078329895896)⟩,⟨powerIntervalFromScaled (21823450216867579/1000000000000000000:ℚ) (35312995648,35619131286), powerIntervalFromScaled (5032891389449719/100000000000000000:ℚ) (121237073151,122057709641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4701702788548,4718548956662), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4858642640848,4875292404857)⟩,⟨powerIntervalFromScaled (542127199320767579/1000000000000000000:ℚ) (4050258288289,4055858611845), powerIntervalFromScaled (57993522037769719/100000000000000000:ℚ) (4474072828207,4479577563205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8547692821432,8554052226287), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8762164700893,8767653864587)⟩,⟨powerIntervalFromScaled (152891053347767579/1000000000000000000:ℚ) (625162016844,627817319104), powerIntervalFromScaled (19533621708929719/100000000000000000:ℚ) (897553373824,900867385506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (42987789/42829120:ℚ) (10077957220904,10078329895896), powerIntervalFromScaled (404540561/401523000:ℚ) (10158473550849,10159234163436)⟩,⟨powerIntervalFromScaled (8297911522290787/250000000000000000:ℚ) (65577791542,66083733162), powerIntervalFromScaled (14845512336562333/250000000000000000:ℚ) (154768102647,155757549697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4858642640848,4875292404857), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434)⟩,⟨powerIntervalFromScaled (136410742647340787/250000000000000000:ℚ) (4089092442122,4094686725835), powerIntervalFromScaled (145328376837962333/250000000000000000:ℚ) (4489778307506,4495278283504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8762164700893,8767653864587), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8979434362547,8984016668592)⟩,⟨powerIntervalFromScaled (37678348893390787/250000000000000000:ℚ) (612062250608,614681813490), powerIntervalFromScaled (47740325336837333/250000000000000000:ℚ) (868037318812,871286888606)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10158473550849,10159234163436), powerIntervalFromScaled (3248564801/3212184000:ℚ) (10239325557586,10240478797847)⟩,⟨powerIntervalFromScaled (21142586209935161/500000000000000000:ℚ) (93754466247,94426180136), powerIntervalFromScaled (66188507735389007/1000000000000000000:ℚ) (181656310638,182772890103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5180666161280,5196838614979)⟩,⟨powerIntervalFromScaled (273324595353335161/500000000000000000:ℚ) (4100228829829,4105821277260), powerIntervalFromScaled (580206305542789007/1000000000000000000:ℚ) (4477160421177,4482664227233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8979434362547,8984016668592), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9199505381331,9203143845522)⟩,⟨powerIntervalFromScaled (73009333826185161/500000000000000000:ℚ) (584127443338,586669345666), powerIntervalFromScaled (184092426565589007/1000000000000000000:ℚ) (822343053415,825489806651)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (13/64:ℚ) (346242781741,351805880488)⟩ ![
    ⟨⟨powerIntervalFromScaled (3248564801/3212184000:ℚ) (10239325557586,10240478797847), powerIntervalFromScaled (1301873983/1284873600:ℚ) (10279877479375,10281228796825)⟩,⟨powerIntervalFromScaled (53213820231963607/1000000000000000000:ℚ) (131634403168,132508748126), powerIntervalFromScaled (64711991987249171/1000000000000000000:ℚ) (175706181005,176795188300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5180666161280,5196838614979), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5262871990174,5278907178262)⟩,⟨powerIntervalFromScaled (553445982088263607/1000000000000000000:ℚ) (4175707932377,4181286721744), powerIntervalFromScaled (570577931617849171/1000000000000000000:ℚ) (4367918033771,4373452710702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9199505381331,9203143845522), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9310592506801,9313745067009)⟩,⟨powerIntervalFromScaled (149962193213563607/1000000000000000000:ℚ) (607564173126,610171365477), powerIntervalFromScaled (168694009612749171/1000000000000000000:ℚ) (722856150111,725765270944)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (346242781741,351805880488), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1301873983/1284873600:ℚ) (10279877479375,10281228796825), powerIntervalFromScaled (543467519/535364000:ℚ) (10320513367857,10322063940496)⟩,⟨powerIntervalFromScaled (6976351076706091/125000000000000000:ℚ) (141226928005,142149701546), powerIntervalFromScaled (66724396364969033/1000000000000000000:ℚ) (183831615114,184958199423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5262871990174,5278907178262), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5345758921783,5361649556107)⟩,⟨powerIntervalFromScaled (68981530881568591/125000000000000000:ℚ) (4157969494305,4163551682340), powerIntervalFromScaled (568424945285069033/1000000000000000000:ℚ) (4343609846587,4349150828438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9310592506801,9313745067009), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9422381295643,9425038569456)⟩,⟨powerIntervalFromScaled (18189168214706091/125000000000000000:ℚ) (581145828304,583679322266), powerIntervalFromScaled (163652893622369033/1000000000000000000:ℚ) (691196667609,694025893376)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (11/64:ℚ) (243387808675,247711799051)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10320513367857,10322063940496), powerIntervalFromScaled (6533850541/6424368000:ℚ) (10361233238809,10362984246459)⟩,⟨powerIntervalFromScaled (57857031710533071/1000000000000000000:ℚ) (148936771043,149897738952), powerIntervalFromScaled (2727682536713157/40000000000000000:ℚ) (189831810581,190985787978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5345758921783,5361649556107), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5429327511205,5445066247729)⟩,⟨powerIntervalFromScaled (549648831583533071/1000000000000000000:ℚ) (4133485406618,4139072095663), powerIntervalFromScaled (22626700321009157/40000000000000000:ℚ) (4312541124414,4318089861835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9422381295643,9425038569456), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9534872184575,9537024744561)⟩,⟨powerIntervalFromScaled (140452981900333071/1000000000000000000:ℚ) (551560717344,554009488341), powerIntervalFromScaled (6320210825569157/40000000000000000:ℚ) (656276131468,659014649728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (243387808675,247711799051), powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330)⟩ ![
    ⟨⟨powerIntervalFromScaled (6533850541/6424368000:ℚ) (10361233238809,10362984246459), powerIntervalFromScaled (3273045427/3212184000:ℚ) (10402037107978,10403989732280)⟩,⟨powerIntervalFromScaled (59356814904817781/1000000000000000000:ℚ) (154671025183,155660000923), powerIntervalFromScaled (69120106268146797/1000000000000000000:ℚ) (193657830607,194829122508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5429327511205,5445066247729), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5513578309902,5529157749039)⟩,⟨powerIntervalFromScaled (546840013228917781/1000000000000000000:ℚ) (4102341868808,4107933962597), powerIntervalFromScaled (562310679028546797/1000000000000000000:ℚ) (4274816151547,4280373845969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9534872184575,9537024744561), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9648065608131,9649703982040)⟩,⟨powerIntervalFromScaled (134785389928817781/1000000000000000000:ℚ) (519023496512,521376274606), powerIntervalFromScaled (151756211691546797/1000000000000000000:ℚ) (618324176077,620960876092)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330), powerIntervalFromScaled (9/64:ℚ) (159371973234,162529172598)⟩ ![
    ⟨⟨powerIntervalFromScaled (3273045427/3212184000:ℚ) (10402037107978,10403989732280), powerIntervalFromScaled (2186110389/2141456000:ℚ) (10442924991088,10445080415498)⟩,⟨powerIntervalFromScaled (6031482196542523/100000000000000000:ℚ) (158370248419,159377118189), powerIntervalFromScaled (34757035576287527/500000000000000000:ℚ) (195289450395,196468090686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5513578309902,5529157749039), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5598511865756,5613924552690)⟩,⟨powerIntervalFromScaled (54343040824622523/100000000000000000:ℚ) (4064639198060,4070237351035), powerIntervalFromScaled (279179975480087527/500000000000000000:ℚ) (4230553987506,4236121541944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9648065608131,9649703982040), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9761961998680,9763076669644)⟩,⟨powerIntervalFromScaled (12851519655082523/100000000000000000:ℚ) (483779093677,486024354406), powerIntervalFromScaled (72455610568637527/500000000000000000:ℚ) (577599469637,580122932067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (159371973234,162529172598), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (2186110389/2141456000:ℚ) (10442924991088,10445080415498), powerIntervalFromScaled (164264287/160609200:ℚ) (10483896903835,10486256313622)⟩,⟨powerIntervalFromScaled (30368058186548069/500000000000000000:ℚ) (160005928742,161020668182), powerIntervalFromScaled (13876004749011027/200000000000000000:ℚ) (194733792657,195909932770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5598511865756,5613924552690), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5684128723112,5699367148121)⟩,⟨powerIntervalFromScaled (269712516461598069/500000000000000000:ℚ) (4020492331101,4026096899093), powerIntervalFromScaled (110764267255651027/200000000000000000:ℚ) (4179889206672,4185467178117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9761961998680,9763076669644), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9876561786450,9877143193184)⟩,⟨powerIntervalFromScaled (60823714208448069/500000000000000000:ℚ) (446105586955,448231554491), powerIntervalFromScaled (27495264597171027/200000000000000000:ℚ) (534392365171,536790863432)⟩⟩]))

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (7/64:ℚ) (93781488011,95879980861)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10483896903835,10486256313622), powerIntervalFromScaled (6582811793/6424368000:ℚ) (10524952861890,10527517444133)⟩,⟨powerIntervalFromScaled (15156560362078823/250000000000000000:ℚ) (159578815649,160591502629), powerIntervalFromScaled (68724664994987541/1000000000000000000:ℚ) (192024543683,193188458544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5684128723112,5699367148121), powerIntervalFromScaled (39604897763/51394944000:ℚ) (5770429422829,5785486021600)⟩,⟨powerIntervalFromScaled (133707345925403823/250000000000000000:ℚ) (3970031517151,3975642509603), powerIntervalFromScaled (548701483067287541/1000000000000000000:ℚ) (4122972931850,4128561485499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9876561786450,9877143193184), powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991865399550,9991903936551)⟩,⟨powerIntervalFromScaled (28546898051628823/250000000000000000:ℚ) (406317958681,408312625426), powerIntervalFromScaled (129458176733487541/1000000000000000000:ℚ) (489028312408,491289829354)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/64:ℚ) (93781488011,95879980861), powerIntervalFromScaled (3/32:ℚ) (67742215049,69364886574)⟩ ![
    ⟨⟨powerIntervalFromScaled (6582811793/6424368000:ℚ) (10524952861890,10527517444133), powerIntervalFromScaled (1099175351/1070728000:ℚ) (10566092880895,10568863824481)⟩,⟨powerIntervalFromScaled (59991327990185891/1000000000000000000:ℚ) (157117964881,158118792074), powerIntervalFromScaled (67555491962139319/1000000000000000000:ℚ) (187221712712,188363810402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39604897763/51394944000:ℚ) (5770429422829,5785486021600), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5857414502328,5872281656271)⟩,⟨powerIntervalFromScaled (529649544811185891/1000000000000000000:ℚ) (3913403282838,3919020316812), powerIntervalFromScaled (543007835868239319/1000000000000000000:ℚ) (4059974310886,4065573176491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991865399550,9991903936551), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10107359281729,10107873263996)⟩,⟨powerIntervalFromScaled (106090384038685891/1000000000000000000:ℚ) (364512329072,366362574998), powerIntervalFromScaled (120864238196139319/1000000000000000000:ℚ) (441872303094,443984568287)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (67742215049,69364886574), powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191)⟩ ![
    ⟨⟨powerIntervalFromScaled (1099175351/1070728000:ℚ) (10566092880895,10568863824481), powerIntervalFromScaled (1654883183/1606092000:ℚ) (10648625164202,10651812404353)⟩,⟨powerIntervalFromScaled (27343275335318297/500000000000000000:ℚ) (137047545091,137949345935), powerIntervalFromScaled (67833605165232919/1000000000000000000:ℚ) (188360610469,189507898612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5857414502328,5872281656271), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6033439933436,6047905126378)⟩,⟨powerIntervalFromScaled (257538639234068297/500000000000000000:ℚ) (3755508676041,3761135881204), powerIntervalFromScaled (538701443021932919/1000000000000000000:ℚ) (4012533591849,4018139237732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10107359281729,10107873263996), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10340355296102,10342003440612)⟩,⟨powerIntervalFromScaled (42833723522368297/500000000000000000:ℚ) (265847685841,267326082532), powerIntervalFromScaled (113706965081832919/1000000000000000000:ℚ) (403795860411,405782008580)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654883183/1606092000:ℚ) (10648625164202,10651812404353), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (42478271976770121/1000000000000000000:ℚ) (94387168100,95062437558), powerIntervalFromScaled (31413741790012769/500000000000000000:ℚ) (168205418609,169259225904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6033439933436,6047905126378), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (483622192477970121/1000000000000000000:ℚ) (3421929745857,3427544514726), powerIntervalFromScaled (262173003328312769/500000000000000000:ℚ) (3855695334930,3861317236764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10340355296102,10342003440612), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (42478271976770121/1000000000000000000:ℚ) (94387168100,95062437558), powerIntervalFromScaled (46827235195012769/500000000000000000:ℚ) (303235598946,304860576770)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (1679363809/1606092000:ℚ) (10982119846267,10987020187824)⟩,⟨powerIntervalFromScaled (18117488261/625000000000:ℚ) (53695861509,54126671679), powerIntervalFromScaled (49558480576229879/1000000000000000000:ℚ) (118507433735,119313747471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (10676263307/12848736000:ℚ) (6765022048485,6777564006248)⟩,⟨powerIntervalFromScaled (562416999219/1250000000000:ℚ) (3075962309391,3081511505449), powerIntervalFromScaled (491655732501729879/1000000000000000000:ℚ) (3506170755572,3511793175650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (4539606761/4282912000:ℚ) (11300198550179,11306777998511)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49558480576229879/1000000000000000000:ℚ) (118507433735,119313747471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679363809/1606092000:ℚ) (10982119846267,10987020187824), powerIntervalFromScaled (845802061/803046000:ℚ) (11150888245577,11156674086987)⟩,⟨powerIntervalFromScaled (15269698046567081/1000000000000000000:ℚ) (20844323552,21041979161), powerIntervalFromScaled (10947507377921177/250000000000000000:ℚ) (98721345406,99420798385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/12848736000:ℚ) (6765022048485,6777564006248), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7147358641316,7158743931151)⟩,⟨powerIntervalFromScaled (415062713630167081/1000000000000000000:ℚ) (2730631602277,2736055882312), powerIntervalFromScaled (116374952322471177/250000000000000000:ℚ) (3234341993260,3239928213075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4539606761/4282912000:ℚ) (11300198550179,11306777998511), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11796876857497,11806163514299)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49679244684632919/1000000000000000000:ℚ) (118933973654,119742531812)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11150888245577,11156674086987), powerIntervalFromScaled (113589629/107072800:ℚ) (11321005324677,11327696116800)⟩,⟨powerIntervalFromScaled (1787573093228973/200000000000000000:ℚ) (9454332397,9555525548), powerIntervalFromScaled (46135719085866929/1000000000000000000:ℚ) (106626358372,107369174359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7147358641316,7158743931151), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7540768100782,7550862363263)⟩,⟨powerIntervalFromScaled (77324248163968973/200000000000000000:ℚ) (2458980564746,2464259961933), powerIntervalFromScaled (446488679511966929/1000000000000000000:ℚ) (3041259821502,3046799261487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11796876857497,11806163514299), powerIntervalFromScaled (4727494971/4282912000:ℚ) (12304756992390,12316915457111)⟩,⟨powerIntervalFromScaled (18463142106133071/1000000000000000000:ℚ) (27589056991,27838735485), powerIntervalFromScaled (17996813712991027/200000000000000000:ℚ) (285857279892,287415062234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (113589629/107072800:ℚ) (11321005324677,11327696116800), powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745)⟩,⟨powerIntervalFromScaled (10659119423030967/1000000000000000000:ℚ) (12261426749,12387740514), powerIntervalFromScaled (28473207663864839/500000000000000000:ℚ) (145489395508,146433362947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7540768100782,7550862363263), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7945281403280,7953947117739)⟩,⟨powerIntervalFromScaled (365273143923630967/1000000000000000000:ℚ) (2261207812183,2266353094622), powerIntervalFromScaled (217485068858614839/500000000000000000:ℚ) (2926154625610,2931657331048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4727494971/4282912000:ℚ) (12304756992390,12316915457111), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287)⟩,⟨powerIntervalFromScaled (20714375721785161/500000000000000000:ℚ) (90964964025,91620922980), powerIntervalFromScaled (123238039531169033/1000000000000000000:ℚ) (454743086545,456896821550)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745), powerIntervalFromScaled (1148136603/1070728000:ℚ) (11578711844085,11586796779087)⟩,⟨powerIntervalFromScaled (7380637663662667/250000000000000000:ℚ) (55163996513,55604292632), powerIntervalFromScaled (14254432984109213/250000000000000000:ℚ) (145758442091,146703740789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7945281403280,7953947117739), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8151711487928,8159610387531)⟩,⟨powerIntervalFromScaled (93060297452562667/250000000000000000:ℚ) (2325172123352,2330363570283), powerIntervalFromScaled (102934199309809213/250000000000000000:ℚ) (2698393268711,2703802600937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13087629748607,13104410262768)⟩,⟨powerIntervalFromScaled (19030302184790787/250000000000000000:ℚ) (223300312616,224601979304), powerIntervalFromScaled (30559699428362333/250000000000000000:ℚ) (449310659504,451446960240)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1148136603/1070728000:ℚ) (11578711844085,11586796779087), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11665289406936,11673848903388)⟩,⟨powerIntervalFromScaled (3788961042870281/100000000000000000:ℚ) (79730588293,80321720504), powerIntervalFromScaled (67852375785032421/1000000000000000000:ℚ) (188437558022,189585196466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8151711487928,8159610387531), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8360928841354,8368025388848)⟩,⟨powerIntervalFromScaled (36847196188270281/100000000000000000:ℚ) (2290500409246,2295667171750), powerIntervalFromScaled (410552411400732421/1000000000000000000:ℚ) (2686942794577,2692346676192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13087629748607,13104410262768), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13354212378659,13372618684608)⟩,⟨powerIntervalFromScaled (83039414667167579/1000000000000000000:ℚ) (253897102996,255326994939), powerIntervalFromScaled (13198736769329719/100000000000000000:ℚ) (503197247504,505502215170)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11665289406936,11673848903388), powerIntervalFromScaled (2308513519/2141456000:ℚ) (11708704891480,11717503522839)⟩,⟨powerIntervalFromScaled (26419767850069251/500000000000000000:ℚ) (130269944313,131137315194), powerIntervalFromScaled (69771681802679599/1000000000000000000:ℚ) (196358739288,197542184011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8360928841354,8368025388848), powerIntervalFromScaled (47496202583/51394944000:ℚ) (8466583896906,8473265823642)⟩,⟨powerIntervalFromScaled (188631652809919251/500000000000000000:ℚ) (2371628932947,2376852216770), powerIntervalFromScaled (400207738360879599/1000000000000000000:ℚ) (2587602821665,2592956248400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13354212378659,13372618684608), powerIntervalFromScaled (19755476829/17131648000:ℚ) (13488559918690,13507795256854)⟩,⟨powerIntervalFromScaled (99120615369620401/1000000000000000000:ℚ) (329721177247,331445651786), powerIntervalFromScaled (63094818850680749/500000000000000000:ℚ) (470911978850,473117020183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (2308513519/2141456000:ℚ) (11708704891480,11717503522839), powerIntervalFromScaled (693778087/642436800:ℚ) (11752204864704,11761243869404)⟩,⟨powerIntervalFromScaled (14743160043321383/250000000000000000:ℚ) (153195525780,154177326437), powerIntervalFromScaled (76576098756117773/1000000000000000000:ℚ) (225272959285,226583078228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47496202583/51394944000:ℚ) (8466583896906,8473265823642), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8572937148407,8579195428645)⟩,⟨powerIntervalFromScaled (94294371062296383/250000000000000000:ℚ) (2370832560005,2376055309880), powerIntervalFromScaled (400788198213517773/1000000000000000000:ℚ) (2593144950696,2598501343893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19755476829/17131648000:ℚ) (13488559918690,13507795256854), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13623612056914,13643687237207)⟩,⟨powerIntervalFromScaled (101409403964882227/1000000000000000000:ℚ) (341021805406,342787722576), powerIntervalFromScaled (32317924151753617/250000000000000000:ℚ) (487988798130,490247102712)⟩⟩])

private theorem secondRLRLRLChecked : secondRLRLRL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11752204864704,11761243869404), powerIntervalFromScaled (6950021183/6424368000:ℚ) (11795789341527,11805069959739)⟩,⟨powerIntervalFromScaled (65667586012218113/1000000000000000000:ℚ) (179549783460,180656636280), powerIntervalFromScaled (83943623514437019/1000000000000000000:ℚ) (257988833154,259435427726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8572937148407,8579195428645), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8679989050385,8685814611711)⟩,⟨powerIntervalFromScaled (377593120815018113/1000000000000000000:ℚ) (2374690230956,2379915563495), powerIntervalFromScaled (401870395144137019/1000000000000000000:ℚ) (2603487784632,2608849665475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13623612056914,13643687237207), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13759369127678,13780294999098)⟩,⟨powerIntervalFromScaled (103197095706562981/1000000000000000000:ℚ) (349933338637,351731530717), powerIntervalFromScaled (131854917923681887/1000000000000000000:ℚ) (502452008289,504754705988)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251), powerIntervalFromScaled (47/128:ℚ) (1207573139507,1219732414554)⟩ ![
    ⟨⟨powerIntervalFromScaled (6950021183/6424368000:ℚ) (11795789341527,11805069959739), powerIntervalFromScaled (13912282679/12848736000:ℚ) (11817613273446,11827015164016)⟩,⟨powerIntervalFromScaled (75123963556223889/1000000000000000000:ℚ) (218995362759,220278490670), powerIntervalFromScaled (42829535252070013/500000000000000000:ℚ) (265809313875,267287556163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8679989050385,8685814611711), powerIntervalFromScaled (96401566741/102789888000:ℚ) (8733777136692,8739382921880)⟩,⟨powerIntervalFromScaled (383887187769823889/1000000000000000000:ℚ) (2433354261256,2438617696212), powerIntervalFromScaled (198619549809170013/500000000000000000:ℚ) (2559318668018,2564656671843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13759369127678,13780294999098), powerIntervalFromScaled (39980674183/34263296000:ℚ) (13827512116857,13848867414389)⟩,⟨powerIntervalFromScaled (55349454055479987/500000000000000000:ℚ) (388126680359,390059357264), powerIntervalFromScaled (127061261481076111/1000000000000000000:ℚ) (475721482993,477941619963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1207573139507,1219732414554), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (13912282679/12848736000:ℚ) (11817613273446,11827015164016), powerIntervalFromScaled (290094229/267682000:ℚ) (11839458336849,11848981810469)⟩,⟨powerIntervalFromScaled (78968634322164883/1000000000000000000:ℚ) (235739860081,237094388599), powerIntervalFromScaled (89694408476567169/1000000000000000000:ℚ) (284499962179,286052429249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96401566741/102789888000:ℚ) (8733777136692,8739382921880), powerIntervalFromScaled (355453673/377904000:ℚ) (8787740054988,8793123778532)⟩,⟨powerIntervalFromScaled (384554437515864883/1000000000000000000:ℚ) (2439600407912,2444867771383), powerIntervalFromScaled (398078022151967169/1000000000000000000:ℚ) (2567301461154,2572643866075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39980674183/34263296000:ℚ) (13827512116857,13848867414389), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13895831463908,13917618914392)⟩,⟨powerIntervalFromScaled (111295475864532831/1000000000000000000:ℚ) (391218318855,393161621645), powerIntervalFromScaled (127895076070135117/1000000000000000000:ℚ) (480337089224,482571643110)⟩⟩]))

private theorem secondRLRLRRChecked : secondRLRLRR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split secondRLRLRL secondRLRLRR

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLRLChecked secondRLRLRRChecked

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (49/128:ℚ) (1318562417059,1331284365758)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11839458336849,11848981810469), powerIntervalFromScaled (2787352661/2569747200:ℚ) (11861324533595,11870969901172)⟩,⟨powerIntervalFromScaled (41477771038050139/500000000000000000:ℚ) (253518633002,254946974923), powerIntervalFromScaled (46935886478631951/500000000000000000:ℚ) (304274797870,305903744559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8787740054988,8793123778532), powerIntervalFromScaled (96965231371/102789888000:ℚ) (8841877861425,8847037232046)⟩,⟨powerIntervalFromScaled (192674404494350139/500000000000000000:ℚ) (2447043276980,2452315289704), powerIntervalFromScaled (199521800571681951/500000000000000000:ℚ) (2576499378686,2581846807558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13895831463908,13917618914392), powerIntervalFromScaled (40168562393/34263296000:ℚ) (13964327210227,13986549545347)⟩,⟨powerIntervalFromScaled (55882769874318049/500000000000000000:ℚ) (393659933641,395611601699), powerIntervalFromScaled (64301211170699861/500000000000000000:ℚ) (484263879704,486510645404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1318562417059,1331284365758), powerIntervalFromScaled (25/64:ℚ) (1375984916460,1388980257437)⟩ ![
    ⟨⟨powerIntervalFromScaled (2787352661/2569747200:ℚ) (11861324533595,11870969901172), powerIntervalFromScaled (6974501809/6424368000:ℚ) (11883211865541,11892979438197)⟩,⟨powerIntervalFromScaled (87085021389626371/1000000000000000000:ℚ) (272367093033,273871600456), powerIntervalFromScaled (98191461291413053/1000000000000000000:ℚ) (325168771023,326876383779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96965231371/102789888000:ℚ) (8841877861425,8847037232046), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8896190612009,8901123332668)⟩,⟨powerIntervalFromScaled (386270631942526371/1000000000000000000:ℚ) (2455689466127,2460966836295), powerIntervalFromScaled (400136128508413053/1000000000000000000:ℚ) (2586919368421,2592272428076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40168562393/34263296000:ℚ) (13964327210227,13986549545347), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14032999397122,14055659353396)⟩,⟨powerIntervalFromScaled (112108806371786947/1000000000000000000:ℚ) (395446028704,397403801418), powerIntervalFromScaled (129182970130273629/1000000000000000000:ℚ) (487494452096,489751227833)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1375984916460,1388980257437), powerIntervalFromScaled (51/128:ℚ) (1434696489363,1447959563024)⟩ ![
    ⟨⟨powerIntervalFromScaled (6974501809/6424368000:ℚ) (11883211865541,11892979438197), powerIntervalFromScaled (273749881/251936000:ℚ) (11905120334543,11915010423616)⟩,⟨powerIntervalFromScaled (4567870034133887/50000000000000000:ℚ) (292320853795,293903812655), powerIntervalFromScaled (6415860338034591/62500000000000000:ℚ) (347217031295,349005423029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8896190612009,8901123332668), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8950678362599,8955382130512)⟩,⟨powerIntervalFromScaled (19366011499653887/50000000000000000:ℚ) (2465546084045,2470829504879), powerIntervalFromScaled (25084743172609591/62500000000000000:ℚ) (2598568878066,2603928156915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14032999397122,14055659353396), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14101848065815,14124948384589)⟩,⟨powerIntervalFromScaled (7020311734346659/62500000000000000:ℚ) (396572207772,398533823265), powerIntervalFromScaled (6481819770731113/50000000000000000:ℚ) (490022440703,492287026587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1434696489363,1447959563024), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (273749881/251936000:ℚ) (11905120334543,11915010423616), powerIntervalFromScaled (3493371061/3212184000:ℚ) (11927049942454,11937062859498)⟩,⟨powerIntervalFromScaled (95773002459176147/1000000000000000000:ℚ) (313415716381,315079341075), powerIntervalFromScaled (53629486012901229/500000000000000000:ℚ) (370454913245,372326118260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8950678362599,8955382130512), powerIntervalFromScaled (24452682079/25697472000:ℚ) (9005341168914,9009813675563)⟩,⟨powerIntervalFromScaled (388497920852676147/1000000000000000000:ℚ) (2476620753592,2481910900915), powerIntervalFromScaled (201351584610101229/500000000000000000:ℚ) (2611455857074,2616821922701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14101848065815,14124948384589), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14170873257441,14194416684876)⟩,⟨powerIntervalFromScaled (56206900550698771/500000000000000000:ℚ) (397035172917,398998366728), powerIntervalFromScaled (129962380078623853/1000000000000000000:ℚ) (491842512071,494112708625)⟩⟩]))

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (53/128:ℚ) (1555998051829,1569778548065)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (11927049942454,11937062859498), powerIntervalFromScaled (13985724557/12848736000:ℚ) (11949000691128,11959136747911)⟩,⟨powerIntervalFromScaled (12541517941066799/125000000000000000:ℚ) (335687656402,337434084511), powerIntervalFromScaled (22401472568268397/200000000000000000:ℚ) (394917923250,396873892254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (9005341168914,9009813675563), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9060179086526,9064418017676)⟩,⟨powerIntervalFromScaled (48725502069004299/125000000000000000:ℚ) (2488921614227,2494219144010), powerIntervalFromScaled (80835648039068397/200000000000000000:ℚ) (2625588757869,2630962154604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14170873257441,14194416684876), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14240075013050,14264064300116)⟩,⟨powerIntervalFromScaled (22474993731471603/200000000000000000:ℚ) (396832726195,398795229936), powerIntervalFromScaled (16270076461495701/125000000000000000:ℚ) (492950363120,495223969747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1555998051829,1569778548065), powerIntervalFromScaled (27/64:ℚ) (1618593519614,1632623183923)⟩ ![
    ⟨⟨powerIntervalFromScaled (13985724557/12848736000:ℚ) (11949000691128,11959136747911), powerIntervalFromScaled (466598829/428291200:ℚ) (11970972582416,11981232090922)⟩,⟨powerIntervalFromScaled (105035135214504501/1000000000000000000:ℚ) (359172812522,361004099626), powerIntervalFromScaled (116899214715012787/1000000000000000000:ℚ) (420641727823,422684323027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9060179086526,9064418017676), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9115192170866,9119195206576)⟩,⟨powerIntervalFromScaled (391238823649104501/1000000000000000000:ℚ) (2502457323748,2507762869641), powerIntervalFromScaled (405781375175212787/1000000000000000000:ℚ) (2640976536439,2646357782922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14240075013050,14264064300116), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14309453373603,14333891276069)⟩,⟨powerIntervalFromScaled (112208217477187213/1000000000000000000:ℚ) (395963774355,397923314345), powerIntervalFromScaled (130230783300195499/1000000000000000000:ℚ) (493342721720,495617535149)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1618593519614,1632623183923), powerIntervalFromScaled (55/128:ℚ) (1682489020758,1696761149636)⟩ ![
    ⟨⟨powerIntervalFromScaled (466598829/428291200:ℚ) (11970972582416,11981232090922), powerIntervalFromScaled (14010205183/12848736000:ℚ) (11992965618166,12003348890594)⟩,⟨powerIntervalFromScaled (54941141776975583/500000000000000000:ℚ) (383907476288,385825590871), powerIntervalFromScaled (30483699960425521/250000000000000000:ℚ) (447662143185,449793133476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9115192170866,9119195206576), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9170380477226,9174145291860)⟩,⟨powerIntervalFromScaled (196401321713675583/500000000000000000:ℚ) (2517237059368,2522551230219), powerIntervalFromScaled (101878210249175521/250000000000000000:ℚ) (2657628652350,2663018239074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14309453373603,14333891276069), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14379008379981,14403897658405)⟩,⟨powerIntervalFromScaled (27978319819249479/250000000000000000:ℚ) (394428336612,396382632498), powerIntervalFromScaled (65086296613574417/500000000000000000:ℚ) (493017349729,495291162425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1682489020758,1696761149636), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (14010205183/12848736000:ℚ) (11992965618166,12003348890594), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12014979800228,12025487148992)⟩,⟨powerIntervalFromScaled (57436944741329451/500000000000000000:ℚ) (409928083058,411934901517), powerIntervalFromScaled (2542287718265597/20000000000000000:ℚ) (476015125910,478236182117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9170380477226,9174145291860), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9225744060753,9229268322998)⟩,⟨powerIntervalFromScaled (197247886041029451/500000000000000000:ℚ) (2533270518129,2538593895480), powerIntervalFromScaled (8187458000145597/20000000000000000:ℚ) (2675555068164,2680953455012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14379008379981,14403897658405), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14448740072975,14474083492697)⟩,⟨powerIntervalFromScaled (2229797805364403/20000000000000000:ℚ) (392227555576,394174318960), powerIntervalFromScaled (64992872443920549/500000000000000000:ℚ) (491973048472,494243647028)⟩⟩]))

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (57/128:ℚ) (1814190588055,1828926533851)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12014979800228,12025487148992), powerIntervalFromScaled (4678228603/4282912000:ℚ) (12037015130447,12047646868176)⟩,⟨powerIntervalFromScaled (120010249013530453/1000000000000000000:ℚ) (437271203935,439368505671), powerIntervalFromScaled (132438236273043419/1000000000000000000:ℚ) (505736764546,508049454783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9225744060753,9229268322998), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9281282976456,9284564349331)⟩,⟨powerIntervalFromScaled (396318500898030453/1000000000000000000:ℚ) (2550567916709,2555901052281), powerIntervalFromScaled (411361810220543419/1000000000000000000:ℚ) (2694766248328,2700173862091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14448740072975,14474083492697), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14518648493294,14544448824427)⟩,⟨powerIntervalFromScaled (110937791001656581/1000000000000000000:ℚ) (389363711418,391300644485), powerIntervalFromScaled (129669946611569547/1000000000000000000:ℚ) (490209666721,492474830237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1814190588055,1828926533851), powerIntervalFromScaled (29/64:ℚ) (1882001782655,1896958588863)⟩ ![
    ⟨⟨powerIntervalFromScaled (4678228603/4282912000:ℚ) (12037015130447,12047646868176), powerIntervalFromScaled (7023463061/6424368000:ℚ) (12059071610670,12069828050207)⟩,⟨powerIntervalFromScaled (25058330680734859/200000000000000000:ℚ) (465973538534,468163001140), powerIntervalFromScaled (137906610062791647/1000000000000000000:ℚ) (536863272084,539269057178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9281282976456,9284564349331), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9336997279206,9340033420076)⟩,⟨powerIntervalFromScaled (79654223283354859/200000000000000000:ℚ) (2569139990606,2574483403767), powerIntervalFromScaled (413479825461891647/1000000000000000000:ℚ) (2715273157518,2720690389402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14518648493294,14544448824427), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14588733681562,14614993698981)⟩,⟨powerIntervalFromScaled (110256726221908353/1000000000000000000:ℚ) (385840239436,387765033614), powerIntervalFromScaled (25844982294745141/200000000000000000:ℚ) (487728111206,489985609667)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1882001782655,1896958588863), powerIntervalFromScaled (59/128:ℚ) (1951123270265,1966293249276)⟩ ![
    ⟨⟨powerIntervalFromScaled (7023463061/6424368000:ℚ) (12059071610670,12069828050207), powerIntervalFromScaled (2811833287/2569747200:ℚ) (12081149242741,12092030697142)⟩,⟨powerIntervalFromScaled (26143677862804339/200000000000000000:ℚ) (496071908508,498355103048), powerIntervalFromScaled (35879940590151311/250000000000000000:ℚ) (569430979166,571931208167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9336997279206,9340033420076), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9392887023733,9395675584323)⟩,⟨powerIntervalFromScaled (80070780119184339/200000000000000000:ℚ) (2588997992758,2594352167976), powerIntervalFromScaled (103931798876751311/250000000000000000:ℚ) (2737087258472,2742514461592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14588733681562,14614993698981), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14658995678321,14685718161655)⟩,⟨powerIntervalFromScaled (27361611182148689/250000000000000000:ℚ) (381661751212,383572085856), powerIntervalFromScaled (25730071427455661/200000000000000000:ℚ) (484530359782,486777952428)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1951123270265,1966293249276), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (2811833287/2569747200:ℚ) (12081149242741,12092030697142), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12103248028501,12114254811039)⟩,⟨powerIntervalFromScaled (27258147792122757/200000000000000000:ℚ) (527603251724,529981638095), powerIntervalFromScaled (74638972156981559/500000000000000000:ℚ) (603476327975,606072233739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9392887023733,9395675584323), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9448952264631,9451490891037)⟩,⟨powerIntervalFromScaled (80513426192162757/200000000000000000:ℚ) (2610153691611,2615519075893), powerIntervalFromScaled (209052083107381559/500000000000000000:ℚ) (2760220509356,2765657996222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14658995678321,14685718161655), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14729434524026,14756622257651)⟩,⟨powerIntervalFromScaled (54253349622018441/500000000000000000:ℚ) (376834059581,378727600706), powerIntervalFromScaled (25589201140117243/200000000000000000:ℚ) (480619477325,482854911040)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12103248028501,12114254811039), powerIntervalFromScaled (7047943687/6424368000:ℚ) (12147509068453,12158767447935)⟩,⟨powerIntervalFromScaled (139782274860130961/1000000000000000000:ℚ) (547677039923,550114511293), powerIntervalFromScaled (8172118850023201/50000000000000000:ℚ) (689884547250,692710414503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9448952264631,9451490891037), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9561609453228,9563641127108)⟩,⟨powerIntervalFromScaled (399294906942830961/1000000000000000000:ℚ) (2578895008501,2584243737627), powerIntervalFromScaled (21443597669373201/50000000000000000:ℚ) (2865797982370,2871278674914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14729434524026,14756622257651), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14870842923690,14898969529965)⟩,⟨powerIntervalFromScaled (4958813627601799/50000000000000000:ℚ) (329994518084,331720001975), powerIntervalFromScaled (134237933342869039/1000000000000000000:ℚ) (515914531827,518257976998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (7047943687/6424368000:ℚ) (12147509068453,12158767447935), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (151653228547176193/1000000000000000000:ℚ) (617704866048,620339875533), powerIntervalFromScaled (43995521677864759/250000000000000000:ℚ) (769427547594,772450357025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9561609453228,9563641127108), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (404341374525276193/1000000000000000000:ℚ) (2627153285612,2632527486744), powerIntervalFromScaled (108643012058489759/250000000000000000:ℚ) (2922202176637,2927703499253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14870842923690,14898969529965), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (24087824703060241/250000000000000000:ℚ) (316213368994,317887524844), powerIntervalFromScaled (132213761292323807/1000000000000000000:ℚ) (504471893855,506780740121)⟩⟩])

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (2357474771/2141456000:ℚ) (12236285073539,12248050415582)⟩,⟨powerIntervalFromScaled (41027745329967689/250000000000000000:ℚ) (694054640979,696891168833), powerIntervalFromScaled (189106716395393397/1000000000000000000:ℚ) (855621509081,858843515132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9789032173852,9790021449614)⟩,⟨powerIntervalFromScaled (102478469479167689/250000000000000000:ℚ) (2680776063766,2686176979015), powerIntervalFromScaled (440795263017493397/1000000000000000000:ℚ) (2984186268544,2989708342950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15155783681301,15185821653239)⟩,⟨powerIntervalFromScaled (93003729336206603/1000000000000000000:ℚ) (300130450784,301743536915), powerIntervalFromScaled (32416535611457311/250000000000000000:ℚ) (490188437144,492453535168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (2357474771/2141456000:ℚ) (12236285073539,12248050415582), powerIntervalFromScaled (208372489/188952000:ℚ) (12280800068026,12292820779098)⟩,⟨powerIntervalFromScaled (88578807401346051/500000000000000000:ℚ) (777026680568,780067623659), powerIntervalFromScaled (50704523399017481/250000000000000000:ℚ) (948762485015,952184799473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9789032173852,9790021449614), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903798567464,9904252308693)⟩,⟨powerIntervalFromScaled (208007230921596051/500000000000000000:ℚ) (2739879665863,2745308126151), powerIntervalFromScaled (111885845891192481/250000000000000000:ℚ) (3051870915914,3057413402999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15155783681301,15185821653239), powerIntervalFromScaled (616963241/503872000:ℚ) (15299316679320,15330327219444)⟩,⟨powerIntervalFromScaled (22282941795032519/250000000000000000:ℚ) (281869445785,283411583386), powerIntervalFromScaled (63296514615953949/500000000000000000:ℚ) (473135879901,475347910731)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (208372489/188952000:ℚ) (12280800068026,12292820779098), powerIntervalFromScaled (592428771/535364000:ℚ) (12370084114096,12382619347248)⟩,⟨powerIntervalFromScaled (186300927145811297/1000000000000000000:ℚ) (836947771381,840127799636), powerIntervalFromScaled (29558515602129369/125000000000000000:ℚ) (1190060627893,1193939647027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903798567464,9904252308693), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10134797339712,10135443559369)⟩,⟨powerIntervalFromScaled (411018505933711297/1000000000000000000:ℚ) (2691447055853,2696853090457), powerIntervalFromScaled (59271034359154369/125000000000000000:ℚ) (3323645019837,3329246848135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15299316679320,15330327219444), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15588509504268,15621499138391)⟩,⟨powerIntervalFromScaled (8172942039045631/125000000000000000:ℚ) (178404474337,179506022925), powerIntervalFromScaled (137587051968488703/1000000000000000000:ℚ) (535027870668,537428244738)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12370084114096,12382619347248), powerIntervalFromScaled (3566812939/3212184000:ℚ) (12459707000310,12472761812232)⟩,⟨powerIntervalFromScaled (107669677275374981/500000000000000000:ℚ) (1036485246350,1040083363238), powerIntervalFromScaled (13402143448505691/50000000000000000:ℚ) (1431925987188,1436187078186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10134797339712,10135443559369), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10368122655461,10369907650644)⟩,⟨powerIntervalFromScaled (212812385354774981/500000000000000000:ℚ) (2833825056053,2839293302480), powerIntervalFromScaled (24578577320425691/50000000000000000:ℚ) (3505284544842,3510906900668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15588509504268,15621499138391), powerIntervalFromScaled (10676263307/8565824000:ℚ) (15880540206863,15915554459475)⟩,⟨powerIntervalFromScaled (2689983502354309/50000000000000000:ℚ) (133779309884,134664574129), powerIntervalFromScaled (64469955086775019/500000000000000000:ℚ) (486141053990,488393640186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (3566812939/3212184000:ℚ) (12459707000310,12472761812232), powerIntervalFromScaled (894763313/803046000:ℚ) (12549668843168,12563248304115)⟩,⟨powerIntervalFromScaled (123382197864856233/500000000000000000:ℚ) (1267340200975,1271348820443), powerIntervalFromScaled (150999186490989663/500000000000000000:ℚ) (1707606296735,1712226787298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10368122655461,10369907650644), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10604231271081,10607194204435)⟩,⟨powerIntervalFromScaled (221184902848856233/500000000000000000:ℚ) (2999935335188,3005462366928), powerIntervalFromScaled (255578403733439663/500000000000000000:ℚ) (3713388690840,3719016911802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (15880540206863,15915554459475), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16175411296440,16212495987368)⟩,⟨powerIntervalFromScaled (20042473836660337/500000000000000000:ℚ) (86643169528,87274457991), powerIntervalFromScaled (59080186297793767/500000000000000000:ℚ) (427357943872,429422752824)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12549668843168,12563248304115), powerIntervalFromScaled (239419571/214145600:ℚ) (12639969758812,12654078952566)⟩,⟨powerIntervalFromScaled (140295242824984743/500000000000000000:ℚ) (1531970955347,1536371121824), powerIntervalFromScaled (169173523723421979/500000000000000000:ℚ) (2019525047113,2024470214471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10604231271081,10607194204435), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10843126172600,10847306551768)⟩,⟨powerIntervalFromScaled (230633862864884743/500000000000000000:ℚ) (3191028774906,3196606072886), powerIntervalFromScaled (266445402327771979/500000000000000000:ℚ) (3948807411173,3954420813590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16175411296440,16212495987368), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16473125262541,16512326504863)⟩,⟨powerIntervalFromScaled (12113598940178021/500000000000000000:ℚ) (41202517403,41549911163), powerIntervalFromScaled (52617134789865257/500000000000000000:ℚ) (360178477675,362013344811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (239419571/214145600:ℚ) (12639969758812,12654078952566), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12730609863026,12745253886860)⟩,⟨powerIntervalFromScaled (63366279430972487/200000000000000000:ℚ) (1832851846075,1837612369711), powerIntervalFromScaled (188550377818161233/500000000000000000:ℚ) (2370120635679,2375342907880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10843126172600,10847306551768), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11084810317521,11090247992200)⟩,⟨powerIntervalFromScaled (96466397324172487/200000000000000000:ℚ) (3408462146139,3414075399829), powerIntervalFromScaled (278392557128761233/500000000000000000:ℚ) (4212951703658,4218522982942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16473125262541,16512326504863), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16773684575237,16815048773231)⟩,⟨powerIntervalFromScaled (3107397368288767/500000000000000000:ℚ) (5529395327,5593163247), powerIntervalFromScaled (18029618296447513/200000000000000000:ℚ) (286626798180,288187589566)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12730609863026,12745253886860), powerIntervalFromScaled (3615774191/3212184000:ℚ) (12821589271239,12836773235881)⟩,⟨powerIntervalFromScaled (355500302291683653/1000000000000000000:ℚ) (2172472300782,2177548939078), powerIntervalFromScaled (418270862066220937/1000000000000000000:ℚ) (2761845188837,2767283386772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11084810317521,11090247992200), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11329286635390,11336021794440)⟩,⟨powerIntervalFromScaled (505575446435783653/1000000000000000000:ℚ) (3653689826632,3659318234072), powerIntervalFromScaled (582850816616720937/1000000000000000000:ℚ) (4507316763990,4512811326343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16773684575237,16815048773231), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17077091685452,17120665532575)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72888927377716347/1000000000000000000:ℚ) (209445881824,210687418357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (3615774191/3212184000:ℚ) (12821589271239,12836773235881), powerIntervalFromScaled (151167271/133841000:ℚ) (12912908098531,12928637128121)⟩,⟨powerIntervalFromScaled (49576228169352271/125000000000000000:ℚ) (2553336055641,2558670736154), powerIntervalFromScaled (461868274776266889/1000000000000000000:ℚ) (3197163613029,3202742229056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11329286635390,11336021794440), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11576558028348,11584631196961)⟩,⟨powerIntervalFromScaled (66376302308852271/125000000000000000:ℚ) (3928255513723,3933871083602), powerIntervalFromScaled (611098538361166889/1000000000000000000:ℚ) (4833474779689,4838850079912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17077091685452,17120665532575), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17383349025271,17429179502169)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6680551506247729/125000000000000000:ℚ) (132477308445,133355950821)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12912908098531,12928637128121), powerIntervalFromScaled (365249513/321218400:ℚ) (13096564468908,13113399054311)⟩,⟨powerIntervalFromScaled (43091675282252423/100000000000000000:ℚ) (2885991099577,2891479371232), powerIntervalFromScaled (5655524227666279/10000000000000000:ℚ) (4311245995276,4316795048585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11576558028348,11584631196961), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12079497514261,12090369609039)⟩,⟨powerIntervalFromScaled (53321969734972423/100000000000000000:ℚ) (3952405634875,3958018640969), powerIntervalFromScaled (6991874297849279/10000000000000000:ℚ) (5896449315757,5901213063438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17383349025271,17429179502169), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18004424029677,18054909847053)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1185083300926279/10000000000000000:ℚ) (429217001126,431287930153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13096564468908,13113399054311), powerIntervalFromScaled (919243939/803046000:ℚ) (13281579887818,13299540685694)⟩,⟨powerIntervalFromScaled (262688362830836829/500000000000000000:ℚ) (3866888955292,3872510015512), powerIntervalFromScaled (669968906016391609/1000000000000000000:ℚ) (5536349858178,5541356500813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12079497514261,12090369609039), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12593651464249,12607488553323)⟩,⟨powerIntervalFromScaled (297290969449386829/500000000000000000:ℚ) (4641875423903,4647325011480), powerIntervalFromScaled (771675601481091609/1000000000000000000:ℚ) (6820752301516,6824743262757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18004424029677,18054909847053), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18636928679695,18692261157977)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179182949939491609/1000000000000000000:ℚ) (790175707130,793247759086)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13281579887818,13299540685694), powerIntervalFromScaled (616909397/535364000:ℚ) (13467955263423,13487063036471)⟩,⟨powerIntervalFromScaled (629782207308083139/1000000000000000000:ℚ) (5053203186846,5058479029273), powerIntervalFromScaled (784289766502155417/1000000000000000000:ℚ) (6985979157934,6989811014928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12593651464249,12607488553323), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13119042161506,13136012906759)⟩,⟨powerIntervalFromScaled (664887220279283139/1000000000000000000:ℚ) (5474472321108,5479517161281), powerIntervalFromScaled (853082608859055417/1000000000000000000:ℚ) (7909147992600,7911984779363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18636928679695,18692261157977), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19280881783796,19341254472298)⟩,⟨powerIntervalFromScaled (44363063725383139/1000000000000000000:ℚ) (100634309161,101344342121), powerIntervalFromScaled (248754887314455417/1000000000000000000:ℚ) (1282459984710,1286493102242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13467955263423,13487063036471), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (74421570074944531/100000000000000000:ℚ) (6465513635774,6469825771073), powerIntervalFromScaled (454292236828962769/500000000000000000:ℚ) (8680390615627,8682268874781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13119042161506,13136012906759), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (74421570074944531/100000000000000000:ℚ) (6465513635774,6469825771073), powerIntervalFromScaled (471737891924812769/500000000000000000:ℚ) (9176937735371,9178142861382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19280881783796,19341254472298), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (163645910810312769/500000000000000000:ℚ) (1922878718658,1927731750071)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T19Pack4Fast.wy smallRowParametersB0T19Pack4Fast.wz smallRowParametersB0T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9567987273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4571939273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-350269/1000000:ℚ)):ℝ)*|t|^p) :=
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB0T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h

#print axioms solution
