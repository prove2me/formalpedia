-- Prove2me | solution 1 for Hlawka310.small_row_band_1_packet_21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:53:47.368746+00:00
-- url     : https://prove2.me/submissions/8a508cf9-2d9c-4fb5-a800-cd477ff93833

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

def smallRowParametersB1T21Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9558357273129/8000000000000:ℚ),(4576965273129/8000000000000:ℚ),(-348931/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8303857128588,8311140491485), powerIntervalFromScaled (1262888051/1606092000:ℚ) (6007035558508,6021494006289)⟩,⟨powerIntervalFromScaled (300351777925287231/500000000000000000:ℚ) (4718020514405,4723399051094), powerIntervalFromScaled (110914086311708253/100000000000000000:ℚ) (11646806233497,11649503592191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (134876767/377904000:ℚ) (1125687895352,1137345567775)⟩,⟨powerIntervalFromScaled (56284394767487231/500000000000000000:ℚ) (399809459513,401766437974), powerIntervalFromScaled (47055190297128253/100000000000000000:ℚ) (3291889343197,3297441698915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4512422403208,4529391799280), powerIntervalFromScaled (298356143/535364000:ℚ) (2895355788008,2912333328371)⟩,⟨powerIntervalFromScaled (144767789400287231/500000000000000000:ℚ) (1609104960746,1613569805819), powerIntervalFromScaled (73096599389658253/100000000000000000:ℚ) (6300767635899,6305183443294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (6007035558508,6021494006289), powerIntervalFromScaled (527248807/803046000:ℚ) (4098485349352,4115765620663)⟩,⟨powerIntervalFromScaled (343370011989839277/500000000000000000:ℚ) (5747020768106,5751850945345), powerIntervalFromScaled (1117038199804543423/1000000000000000000:ℚ) (11769055797624,11771968184090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134876767/377904000:ℚ) (1125687895352,1137345567775), powerIntervalFromScaled (273875517/1070728000:ℚ) (555511414628,563137238382)⟩,⟨powerIntervalFromScaled (166221315253639277/500000000000000000:ℚ) (1972614245396,1977476743726), powerIntervalFromScaled (628623355953143423/1000000000000000000:ℚ) (5044765609748,5050003720813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2895355788008,2912333328371), powerIntervalFromScaled (28611583/66920500:ℚ) (1650757748227,1664843892808)⟩,⟨powerIntervalFromScaled (220983631933589277/500000000000000000:ℚ) (3001432217987,3006915911798), powerIntervalFromScaled (806122132012743423/1000000000000000000:ℚ) (7278486078264,7281993718019)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (4098485349352,4115765620663), powerIntervalFromScaled (846107177/1606092000:ℚ) (2569854382569,2586377810831)⟩,⟨powerIntervalFromScaled (770108780002937463/1000000000000000000:ℚ) (6804328707745,6808303423083), powerIntervalFromScaled (280729908168522319/250000000000000000:ℚ) (11860364873025,11863439127030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (555511414628,563137238382), powerIntervalFromScaled (198720233/1284873600:ℚ) (191200562459,194802868978)⟩,⟨powerIntervalFromScaled (532243397991937463/1000000000000000000:ℚ) (3947341768438,3952910855547), powerIntervalFromScaled (191914198611497319/250000000000000000:ℚ) (6772420598191,6776424984770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1650757748227,1664843892808), powerIntervalFromScaled (31885837/107072800:ℚ) (766844952133,776190595628)⟩,⟨powerIntervalFromScaled (589807836959337463/1000000000000000000:ℚ) (4592430026350,4597853534933), powerIntervalFromScaled (219456864972147319/250000000000000000:ℚ) (8252563217810,8254967556326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2569854382569,2586377810831), powerIntervalFromScaled (31885837/80304600:ℚ) (1411164636930,1424259453434)⟩,⟨powerIntervalFromScaled (850498082786092207/1000000000000000000:ℚ) (7876679379173,7879531311071), powerIntervalFromScaled (1126906178149942591/1000000000000000000:ℚ) (11922384348278,11925569157429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198720233/1284873600:ℚ) (191200562459,194802868978), powerIntervalFromScaled (85987307/1606092000:ℚ) (20172862532,20772123204)⟩,⟨powerIntervalFromScaled (711398905346292207/1000000000000000000:ℚ) (6053752456278,6058362624557), powerIntervalFromScaled (887748683964642591/1000000000000000000:ℚ) (8390405411225,8392639046942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (766844952133,776190595628), powerIntervalFromScaled (44982853/267682000:ℚ) (227985378935,232088016873)⟩,⟨powerIntervalFromScaled (732180156986592207/1000000000000000000:ℚ) (6316199632198,6320602803950), powerIntervalFromScaled (945887456629642591/1000000000000000000:ℚ) (9212743430046,9213889259229)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1411164636930,1424259453434), powerIntervalFromScaled (429326303/1606092000:ℚ) (609924677102,618024987037)⟩,⟨powerIntervalFromScaled (927456444831790937/1000000000000000000:ℚ) (8949377415725,8950884232742), powerIntervalFromScaled (564571460510910959/500000000000000000:ℚ) (11957227171650,11960474306733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (20172862532,20772123204), powerIntervalFromScaled (101900903/2141456000:ℚ) (15712092215,16197923020)⟩,⟨powerIntervalFromScaled (864844184819590937/1000000000000000000:ℚ) (8073290947325,8075912068543), powerIntervalFromScaled (494397093999410959/500000000000000000:ℚ) (9835273215115,9835520992503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (227985378935,232088016873), powerIntervalFromScaled (20502227/535364000:ℚ) (9914754655,10243549095)⟩,⟨powerIntervalFromScaled (867455452587090937/1000000000000000000:ℚ) (8109245387615,8111823510589), powerIntervalFromScaled (504962888682860959/500000000000000000:ℚ) (10146418847952,10146642883692)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (609924677102,618024987037), powerIntervalFromScaled (650262169/3212184000:ℚ) (338322371554,343769890419)⟩,⟨powerIntervalFromScaled (203831940992352283/200000000000000000:ℚ) (10283242927659,10283679224604), powerIntervalFromScaled (68357073312701839/62500000000000000:ℚ) (11409171897842,11411456881088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101900903/2141456000:ℚ) (15712092215,16197923020), powerIntervalFromScaled (252211471/2569747200:ℚ) (72907767377,74619967390)⟩,⟨powerIntervalFromScaled (195573094213472283/200000000000000000:ℚ) (9675469649423,9675953806483), powerIntervalFromScaled (64396216567376839/62500000000000000:ℚ) (10449683444048,10450381677925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (9914754655,10243549095), powerIntervalFromScaled (1138361/42829120:ℚ) (4571162049,4740031297)⟩,⟨powerIntervalFromScaled (196970692935332283/200000000000000000:ℚ) (9777553554181,9777887166884), powerIntervalFromScaled (64558439325564339/62500000000000000:ℚ) (10488447671695,10489207492500)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (650262169/3212184000:ℚ) (338322371554,343769890419), powerIntervalFromScaled (110467933/803046000:ℚ) (149145826751,152133952249)⟩,⟨powerIntervalFromScaled (1045704694690723191/1000000000000000000:ℚ) (10679828377361,10680895434794), powerIntervalFromScaled (44095514008437879/40000000000000000:ℚ) (11542595679562,11545111280637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252211471/2569747200:ℚ) (72907767377,74619967390), powerIntervalFromScaled (477677323/3212184000:ℚ) (175933492763,179318535218)⟩,⟨powerIntervalFromScaled (1012858258493823191/1000000000000000000:ℚ) (10189807329369,10190098373419), powerIntervalFromScaled (42428803377253879/40000000000000000:ℚ) (10906279856268,10907717184748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1138361/42829120:ℚ) (4571162049,4740031297), powerIntervalFromScaled (12240313/133841000:ℚ) (62769851791,64289355167)⟩,⟨powerIntervalFromScaled (1024361176498923191/1000000000000000000:ℚ) (10360574134509,10361131626218), powerIntervalFromScaled (42702149798565879/40000000000000000:ℚ) (11009843333138,11011452391473)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (149145826751,152133952249), powerIntervalFromScaled (46696259/642436800:ℚ) (38572479713,39597069198)⟩,⟨powerIntervalFromScaled (42841400776304441/40000000000000000:ℚ) (11062722192887,11064419507912), powerIntervalFromScaled (555236493106034951/500000000000000000:ℚ) (11667398597753,11670132040668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (175933492763,179318535218), powerIntervalFromScaled (853453743/4282912000:ℚ) (327200962797,332521832016)⟩,⟨powerIntervalFromScaled (41357023529388441/40000000000000000:ℚ) (10503253595189,10504036996575), powerIntervalFromScaled (538833120855434951/500000000000000000:ℚ) (11163671578088,11165538447596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (62769851791,64289355167), powerIntervalFromScaled (167385983/1070728000:ℚ) (195598106321,199261890600)⟩,⟨powerIntervalFromScaled (41890063295052441/40000000000000000:ℚ) (10703087010293,10704191763894), powerIntervalFromScaled (544491302904034951/500000000000000000:ℚ) (11336621626672,11338782204335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (46696259/642436800:ℚ) (38572479713,39597069198), powerIntervalFromScaled (12545429/1606092000:ℚ) (340844277,357790544)⟩,⟨powerIntervalFromScaled (547373114364915363/500000000000000000:ℚ) (11425035064379,11427347342672), powerIntervalFromScaled (111792070528193667/100000000000000000:ℚ) (11782742242194,11785678822733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (327200962797,332521832016), powerIntervalFromScaled (1605006583/6424368000:ℚ) (528457887791,535838507474)⟩,⟨powerIntervalFromScaled (520564146777365363/500000000000000000:ℚ) (10611113750540,10612069890329), powerIntervalFromScaled (108124090208243667/100000000000000000:ℚ) (11218211651523,11220170705215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (195598106321,199261890600), powerIntervalFromScaled (118424731/535364000:ℚ) (408283354805,414489699379)⟩,⟨powerIntervalFromScaled (526631587182115363/500000000000000000:ℚ) (10793629669053,10794881899493), powerIntervalFromScaled (109440118773003667/100000000000000000:ℚ) (11419735975127,11422039131782)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (12545429/1606092000:ℚ) (340844277,357790544), powerIntervalFromScaled (12240313/100380750:ℚ) (115510436455,117966801409)⟩,⟨powerIntervalFromScaled (275468960678154207/250000000000000000:ℚ) (11534706777945,11537208677814), powerIntervalFromScaled (563862889527312769/500000000000000000:ℚ) (11935147884075,11938355506345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (528457887791,535838507474), powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255)⟩,⟨powerIntervalFromScaled (250975971582004207/250000000000000000:ℚ) (10057506284086,10057593888244), powerIntervalFromScaled (537422105610562769/500000000000000000:ℚ) (11120674912415,11122469394224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (408283354805,414489699379), powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255)⟩,⟨powerIntervalFromScaled (250975971582004207/250000000000000000:ℚ) (10057506284086,10057593888244), powerIntervalFromScaled (543430832259862769/500000000000000000:ℚ) (11304142040892,11306247152851)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (115510436455,117966801409), powerIntervalFromScaled (600080453/3212184000:ℚ) (285356138518,290183776763)⟩,⟨powerIntervalFromScaled (10986716223237/10000000000000:ℚ) (11485376121180,11487792531465), powerIntervalFromScaled (279846515775026347/250000000000000000:ℚ) (11805479181676,11808456008672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255), powerIntervalFromScaled (5158968977/12848736000:ℚ) (1444938364341,1458183893905)⟩,⟨powerIntervalFromScaled (1963743221219/2000000000000:ℚ) (9733951089864,9734349202114), powerIntervalFromScaled (255577965163076347/250000000000000000:ℚ) (10330084423506,10330594026003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255), powerIntervalFromScaled (445239899/1070728000:ℚ) (1556322590404,1570039114781)⟩,⟨powerIntervalFromScaled (9706860885219/10000000000000:ℚ) (9570949322822,9571585927018), powerIntervalFromScaled (255577965163076347/250000000000000000:ℚ) (10330084423506,10330594026003)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (600080453/3212184000:ℚ) (285356138518,290183776763), powerIntervalFromScaled (80847089/321218400:ℚ) (536823627087,544280759770)⟩,⟨powerIntervalFromScaled (269105059615872321/250000000000000000:ℚ) (11144680823908,11146515690113), powerIntervalFromScaled (278292965823670793/250000000000000000:ℚ) (11709154381256,11711961162947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5158968977/12848736000:ℚ) (1444938364341,1458183893905), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1858021658126,1872831243137)⟩,⟨powerIntervalFromScaled (235891297531697321/250000000000000000:ℚ) (9179424836960,9180616971867), powerIntervalFromScaled (249303410178095793/250000000000000000:ℚ) (9958958043011,9959020164211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (445239899/1070728000:ℚ) (1556322590404,1570039114781), powerIntervalFromScaled (257351689/535364000:ℚ) (2116318656471,2131877676073)⟩,⟨powerIntervalFromScaled (229415136708297321/250000000000000000:ℚ) (8810404196867,8812096790011), powerIntervalFromScaled (246518804526520793/250000000000000000:ℚ) (9795436856104,9795743929453)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (536823627087,544280759770), powerIntervalFromScaled (1016861327/3212184000:ℚ) (872927127861,883025767890)⟩,⟨powerIntervalFromScaled (105311642484886333/100000000000000000:ℚ) (10791416514465,10792665126278), powerIntervalFromScaled (553492746494584637/500000000000000000:ℚ) (11613512570671,11616151705763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1858021658126,1872831243137), powerIntervalFromScaled (126632801/251936000:ℚ) (2326283738467,2342341025315)⟩,⟨powerIntervalFromScaled (90718489910636333/100000000000000000:ℚ) (8662563563837,8664450140483), powerIntervalFromScaled (487432844942634637/500000000000000000:ℚ) (9631753242152,9632301370472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2116318656471,2131877676073), powerIntervalFromScaled (584166857/1070728000:ℚ) (2767823788688,2784645147698)⟩,⟨powerIntervalFromScaled (86295448686806333/100000000000000000:ℚ) (8047303833506,8049955881989), powerIntervalFromScaled (474517995025384637/500000000000000000:ℚ) (9257978782666,9259061452404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (1016861327/3212184000:ℚ) (872927127861,883025767890), powerIntervalFromScaled (306312941/803046000:ℚ) (1296047248649,1308599003444)⟩,⟨powerIntervalFromScaled (514630254334215049/500000000000000000:ℚ) (10433582989478,10434255707909), powerIntervalFromScaled (44036380631103559/40000000000000000:ℚ) (11519822531081,11522298602803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126632801/251936000:ℚ) (2326283738467,2342341025315), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2850432268466,2867357881686)⟩,⟨powerIntervalFromScaled (436692310422115049/500000000000000000:ℚ) (8191074339272,8193553703690), powerIntervalFromScaled (38222954188679559/40000000000000000:ℚ) (9352136277171,9353086408650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (584166857/1070728000:ℚ) (2767823788688,2784645147698), powerIntervalFromScaled (10212974/16730125:ℚ) (3512242111744,3529619705394)⟩,⟨powerIntervalFromScaled (403579219236715049/500000000000000000:ℚ) (7292281614940,7295774949258), powerIntervalFromScaled (36456793987795559/40000000000000000:ℚ) (8722233650590,8724042389726)⟩⟩]))

private theorem firstRLLChecked : firstRLL.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1296047248649,1308599003444), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1808162955114,1822808997984)⟩,⟨powerIntervalFromScaled (40203529561302121/40000000000000000:ℚ) (10074973301913,10075087614224), powerIntervalFromScaled (1094985163119476809/1000000000000000000:ℚ) (11428705045523,11431023643366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2850432268466,2867357881686), powerIntervalFromScaled (310303069/513949440:ℚ) (3431114635420,3448470947973)⟩,⟨powerIntervalFromScaled (33700881761346121/40000000000000000:ℚ) (7768045017287,7771021302390), powerIntervalFromScaled (939546661137776809/1000000000000000000:ℚ) (9121860997436,9123132701792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3512242111744,3529619705394), powerIntervalFromScaled (144618763/214145600:ℚ) (4350837192876,4367950193098)⟩,⟨powerIntervalFromScaled (30022964780846121/40000000000000000:ℚ) (6551464811083,6555668353882), powerIntervalFromScaled (873365676809976809/1000000000000000000:ℚ) (8190812470628,8193292153075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1808162955114,1822808997984), powerIntervalFromScaled (821016319/1606092000:ℚ) (2410973882145,2427206307472)⟩,⟨powerIntervalFromScaled (61296793434579411/62500000000000000:ℚ) (9717547390888,9717969692033), powerIntervalFromScaled (217847247336447717/200000000000000000:ℚ) (11340507668000,11342674891385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3431114635420,3448470947973), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4068927971438,4086223126956)⟩,⟨powerIntervalFromScaled (50927938312804411/62500000000000000:ℚ) (7394895462053,7398281153851), powerIntervalFromScaled (185388213730327717/200000000000000000:ℚ) (8942048421505,8943565117845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4350837192876,4367950193098), powerIntervalFromScaled (396278647/535364000:ℚ) (5284759104746,5300681144136)⟩,⟨powerIntervalFromScaled (43337575705429411/62500000000000000:ℚ) (5829373002081,5834146493756), powerIntervalFromScaled (166993762581207717/200000000000000000:ℚ) (7665617626908,7668709052506)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2410973882145,2427206307472), powerIntervalFromScaled (74016923/128487360:ℚ) (3105973288476,3123151201172)⟩,⟨powerIntervalFromScaled (478173952102189041/500000000000000000:ℚ) (9363304307196,9364238622766), powerIntervalFromScaled (27091938690424219/25000000000000000:ℚ) (11255437356171,11257459560915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4068927971438,4086223126956), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4764426825356,4781118181025)⟩,⟨powerIntervalFromScaled (395275603109539041/500000000000000000:ℚ) (7072217372665,7075934138154), powerIntervalFromScaled (22947053467191719/25000000000000000:ℚ) (8813540155663,8815228593153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5284759104746,5300681144136), powerIntervalFromScaled (862020773/1070728000:ℚ) (6315064231216,6328771072701)⟩,⟨powerIntervalFromScaled (317892958525739041/500000000000000000:ℚ) (5129716013277,5134912273015), powerIntervalFromScaled (19907475633921719/25000000000000000:ℚ) (7148136861668,7151777702312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (3105973288476,3123151201172), powerIntervalFromScaled (257351689/401523000:ℚ) (3894495282492,3911857410815)⟩,⟨powerIntervalFromScaled (931966651662570783/1000000000000000000:ℚ) (9013597880593,9015017741813), powerIntervalFromScaled (1078318694030809063/1000000000000000000:ℚ) (11173619956301,11175503610484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4764426825356,4781118181025), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5518129172796,5533626283632)⟩,⟨powerIntervalFromScaled (769789764380870783/1000000000000000000:ℚ) (6800174574155,6804153165268), powerIntervalFromScaled (912473340342809063/1000000000000000000:ℚ) (8737097687220,8738886940384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6315064231216,6328771072701), powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709)⟩,⟨powerIntervalFromScaled (577841765873170783/1000000000000000000:ℚ) (4455763848599,4461230372924), powerIntervalFromScaled (757409599756809063/1000000000000000000:ℚ) (6639595370551,6643720810673)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3894495282492,3911857410815), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4777747243768,4794422125321)⟩,⟨powerIntervalFromScaled (907669390401057409/1000000000000000000:ℚ) (8669383330052,8671261041987), powerIntervalFromScaled (1073166007525088269/1000000000000000000:ℚ) (11095130905041,11096882501556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5518129172796,5533626283632), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6330521216001,6344188449373)⟩,⟨powerIntervalFromScaled (752692757995857409/1000000000000000000:ℚ) (6578740131917,6582919693745), powerIntervalFromScaled (910802618494688269/1000000000000000000:ℚ) (8713528719662,8715348852696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8668667554694,8674511469482)⟩,⟨powerIntervalFromScaled (519660455984957409/1000000000000000000:ℚ) (3810567471893,3816147695957), powerIntervalFromScaled (718342513872988269/1000000000000000000:ℚ) (6141044818166,6145588015312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4777747243768,4794422125321), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5756833092994,5771847493748)⟩,⟨powerIntervalFromScaled (883509278090068637/1000000000000000000:ℚ) (8331414692149,8333721804770), powerIntervalFromScaled (1068223656530107793/1000000000000000000:ℚ) (11020012651965,11021638653299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6330521216001,6344188449373), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7202061280639,7213220127998)⟩,⟨powerIntervalFromScaled (739372014665068637/1000000000000000000:ℚ) (6407856471180,6412183421944), powerIntervalFromScaled (912946259306807793/1000000000000000000:ℚ) (8743772898253,8745553388098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8668667554694,8674511469482), powerIntervalFromScaled (107041121/107072800:ℚ) (9993728719815,9993758292094)⟩,⟨powerIntervalFromScaled (461318198255468637/1000000000000000000:ℚ) (3197121634152,3202656035800), powerIntervalFromScaled (679131625437507793/1000000000000000000:ℚ) (5653420371979,5658312803980)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5756833092994,5771847493748), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6832770586391,6845056589803)⟩,⟨powerIntervalFromScaled (214882817602977681/250000000000000000:ℚ) (8000296449470,8003004118190), powerIntervalFromScaled (26587357914518049/25000000000000000:ℚ) (10948285250535,10949792053151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7202061280639,7213220127998), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8133183024645,8141114161893)⟩,⟨powerIntervalFromScaled (182481378300727681/250000000000000000:ℚ) (6287552802298,6291979384413), powerIntervalFromScaled (22974287445405549/25000000000000000:ℚ) (8828961938253,8830629914800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993728719815,9993758292094), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11411572016740,11418715561380)⟩,⟨powerIntervalFromScaled (100541343313552681/250000000000000000:ℚ) (2611672635621,2616996285937), powerIntervalFromScaled (15995118847465549/25000000000000000:ℚ) (5177580129475,5182751867042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6832770586391,6845056589803), powerIntervalFromScaled (144618763/160609200:ℚ) (8006504535947,8014905603975)⟩,⟨powerIntervalFromScaled (835774140892932853/1000000000000000000:ℚ) (7676517635881,7679596906685), powerIntervalFromScaled (1058979599614862537/1000000000000000000:ℚ) (10879953141561,10881347052826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8133183024645,8141114161893), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9124298113408,9128243250165)⟩,⟨powerIntervalFromScaled (724440376273932853/1000000000000000000:ℚ) (6218035415697,6222517983640), powerIntervalFromScaled (928938355789462537/1000000000000000000:ℚ) (8970461934995,8971940279872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11411572016740,11418715561380), powerIntervalFromScaled (151167271/133841000:ℚ) (12928637128118,12944385317016)⟩,⟨powerIntervalFromScaled (342826169588832853/1000000000000000000:ℚ) (2064095915919,2069041651525), powerIntervalFromScaled (601099456579962537/1000000000000000000:ℚ) (4722604377845,4727981176420)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (8006504535947,8014905603975), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9278917152543,9282193374094)⟩,⟨powerIntervalFromScaled (812271863414956577/1000000000000000000:ℚ) (7360475465789,7363897506319), powerIntervalFromScaled (210936068127342393/200000000000000000:ℚ) (10815009679673,10816296903117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9124298113408,9128243250165), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174962024125,10175798474433)⟩,⟨powerIntervalFromScaled (722911353381056577/1000000000000000000:ℚ) (6198701264131,6203199194047), powerIntervalFromScaled (188580196578122393/200000000000000000:ℚ) (9169902300663,9171107636233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12928637128118,12944385317016), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14545601902896,14571455606280)⟩,⟨powerIntervalFromScaled (283345640196356577/1000000000000000000:ℚ) (1558658280751,1563058661344), powerIntervalFromScaled (112493416283922393/200000000000000000:ℚ) (4282128757849,4287640739154)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9278917152543,9282193374094), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10647668982404,10650836297251)⟩,⟨powerIntervalFromScaled (788737863277035721/1000000000000000000:ℚ) (7048320159576,7052060569059), powerIntervalFromScaled (525298397850610723/500000000000000000:ℚ) (10753440254672,10754626880961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174962024125,10175798474433), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11281608812489,11288058215975)⟩,⟨powerIntervalFromScaled (725015671404635721/1000000000000000000:ℚ) (6225314904504,6229791664895), powerIntervalFromScaled (480496154271510723/500000000000000000:ℚ) (9430403957993,9431242824669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14545601902896,14571455606280), powerIntervalFromScaled (674132563/535364000:ℚ) (16263082252074,16300608613803)⟩,⟨powerIntervalFromScaled (223760631621835721/1000000000000000000:ℚ) (1100586764044,1104276595410), powerIntervalFromScaled (261964160332960723/500000000000000000:ℚ) (3856784470095,3862361750692)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10647668982404,10650836297251), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12112037913043,12123042173953)⟩,⟨powerIntervalFromScaled (76504896863611747/100000000000000000:ℚ) (6738537479455,6742573124416), powerIntervalFromScaled (1047045513994083617/1000000000000000000:ℚ) (10699987679226,10701087405177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11281608812489,11288058215975), powerIntervalFromScaled (950273073/856582400:ℚ) (12448507155647,12461435273860)⟩,⟨powerIntervalFromScaled (73120965864541747/100000000000000000:ℚ) (6303863637887,6308276914879), powerIntervalFromScaled (983651530985583617/1000000000000000000:ℚ) (9759970618540,9760330276548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16263082252074,16300608613803), powerIntervalFromScaled (283545721/214145600:ℚ) (18081664972574,18132494631333)⟩,⟨powerIntervalFromScaled (16410372289811747/100000000000000000:ℚ) (696845738813,699666821151), powerIntervalFromScaled (485504187027083617/1000000000000000000:ℚ) (3447222163424,3452795048817)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12112037913043,12123042173953), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (741550195499835139/1000000000000000000:ℚ) (6435700017749,6440003419307), powerIntervalFromScaled (522088104347962769/500000000000000000:ℚ) (10656862363031,10657892274173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12448507155647,12461435273860), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (741550195499835139/1000000000000000000:ℚ) (6435700017749,6440003419307), powerIntervalFromScaled (505264642217762769/500000000000000000:ℚ) (10155343383458,10155581179054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18081664972574,18132494631333), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (223606751371412769/500000000000000000:ℚ) (3054092332054,3059591524171)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T21Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T21Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8303857128588,8311140491485), powerIntervalFromScaled (747879557/803046000:ℚ) (8599504468253,8605626918520)⟩,⟨powerIntervalFromScaled (55235889889021747/100000000000000000:ℚ) (4169187061726,4174722905925), powerIntervalFromScaled (430281345926112769/500000000000000000:ℚ) (8014450538988,8017141504172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (3224389291/6424368000:ℚ) (2319039611917,2335081248725)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (116754062436362769/500000000000000000:ℚ) (1171976912283,1175794000671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4512422403208,4529391799280), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5145148801966,5161301982163)⟩,⟨powerIntervalFromScaled (17321542635221747/100000000000000000:ℚ) (754617930510,757581372220), powerIntervalFromScaled (258065099108262769/500000000000000000:ℚ) (3772473714977,3778055726455)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8599504468253,8605626918520), powerIntervalFromScaled (25337329/26768200:ℚ) (8900621312730,8905512288297)⟩,⟨powerIntervalFromScaled (345061647649656577/1000000000000000000:ℚ) (2083964825918,2088927816621), powerIntervalFromScaled (306829869892610723/500000000000000000:ℚ) (4868771581508,4874089454107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3224389291/6424368000:ℚ) (2319039611917,2335081248725), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2769867388184,2786691465336)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (282984837983943423/1000000000000000000:ℚ) (1555733788958,1560130357141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5145148801966,5161301982163), powerIntervalFromScaled (829583349/1070728000:ℚ) (5821882518250,5836757213918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (153392116173660723/500000000000000000:ℚ) (1752370534302,1757005598290)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8900621312730,8905512288297), powerIntervalFromScaled (49037531/50190375:ℚ) (9519306029875,9521518319609)⟩,⟨powerIntervalFromScaled (21793734206157409/1000000000000000000:ℚ) (35547667145,35853026699), powerIntervalFromScaled (439028490214862537/1000000000000000000:ℚ) (2972062696848,2977537139619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2769867388184,2786691465336), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (131445960664037463/1000000000000000000:ℚ) (502448912459,504733328389), powerIntervalFromScaled (591281658248442591/1000000000000000000:ℚ) (4609354366340,4614772115085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5821882518250,5836757213918), powerIntervalFromScaled (461763727/535364000:ℚ) (7308593026663,7319409960604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (286080145241842591/1000000000000000000:ℚ) (1580880193011,1585309271290)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9519306029875,9521518319609), powerIntervalFromScaled (265613603/267682000:ℚ) (9836894788606,9837657873651)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (117301810243509063/1000000000000000000:ℚ) (424831686185,426871838090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4378853597109,4395943696428)⟩,⟨powerIntervalFromScaled (426869607478790937/1000000000000000000:ℚ) (2851541563682,2856973384522), powerIntervalFromScaled (303388958587560959/500000000000000000:ℚ) (4788508608358,4793859674829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7308593026663,7319409960604), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8119144246305,8127127921786)⟩,⟨powerIntervalFromScaled (53751184942990937/1000000000000000000:ℚ) (134485733062,135367521697), powerIntervalFromScaled (127928836506060959/500000000000000000:ℚ) (1341000651116,1345093362287)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9836894788606,9837657873651), powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997755266196,9997765853383)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3013824714933089/62500000000000000:ℚ) (114598818409,115378213154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4378853597109,4395943696428), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4684916764643,4701702788551)⟩,⟨powerIntervalFromScaled (103031437790252283/200000000000000000:ℚ) (3761995971971,3767578373027), powerIntervalFromScaled (37126582161789339/62500000000000000:ℚ) (4640913874340,4646320631085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8119144246305,8127127921786), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8541338144402,8547692821435)⟩,⟨powerIntervalFromScaled (26111637132572283/200000000000000000:ℚ) (497455136443,499724418541), powerIntervalFromScaled (13749765604314339/62500000000000000:ℚ) (1073405336407,1077044889610)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997755266196,9997765853383), powerIntervalFromScaled (42987789/42829120:ℚ) (10078329895893,10078702584667)⟩,⟨powerIntervalFromScaled (22919853548923191/1000000000000000000:ℚ) (38287856250,38612405318), powerIntervalFromScaled (51307924960189277/1000000000000000000:ℚ) (125573344343,126409842436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4684916764643,4701702788551), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4842049737973,4858642640851)⟩,⟨powerIntervalFromScaled (544925847930523191/1000000000000000000:ℚ) (4086757182323,4092307520823), powerIntervalFromScaled (582591775115489277/1000000000000000000:ℚ) (4509855415673,4515305663950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8541338144402,8547692821435), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8756678973801,8762164700896)⟩,⟨powerIntervalFromScaled (154573641926023191/1000000000000000000:ℚ) (638027560764,640696211913), powerIntervalFromScaled (196949637139589277/1000000000000000000:ℚ) (911856215473,915174387336)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (42987789/42829120:ℚ) (10078329895893,10078702584667), powerIntervalFromScaled (404540561/401523000:ℚ) (10159234163433,10159994832971)⟩,⟨powerIntervalFromScaled (34106015935058883/1000000000000000000:ℚ) (68784443487,69305888760), powerIntervalFromScaled (2407114863189879/40000000000000000:ℚ) (158844017450,159845154469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4842049737973,4858642640851), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778)⟩,⟨powerIntervalFromScaled (548275941954358883/1000000000000000000:ℚ) (4123843004071,4129387130464), powerIntervalFromScaled (23352235494869879/40000000000000000:ℚ) (4523714973837,4529160893010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8756678973801,8762164700896), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8974854393715,8979434362550)⟩,⟨powerIntervalFromScaled (152162062977158883/1000000000000000000:ℚ) (623410151559,626039669634), powerIntervalFromScaled (7693718551557879/40000000000000000:ℚ) (880594510445,883845687089)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (15/64:ℚ) (461542740407,468287765460)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10159234163433,10159994832971), powerIntervalFromScaled (2161629763/2141456000:ℚ) (10199813925933,10200770354857)⟩,⟨powerIntervalFromScaled (1884029438024441/40000000000000000:ℚ) (110695729099,111454436273), powerIntervalFromScaled (59718870363743017/1000000000000000000:ℚ) (157061478281,158054085936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778), powerIntervalFromScaled (37350239243/51394944000:ℚ) (5082890343606,5099140876323)⟩,⟨powerIntervalFromScaled (22290547352160441/40000000000000000:ℚ) (4223868432434,4229393294985), powerIntervalFromScaled (575449905366843017/1000000000000000000:ℚ) (4428605678148,4434079999617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8974854393715,8979434362550), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9085006311518,9089119480304)⟩,⟨powerIntervalFromScaled (6330632936236441/40000000000000000:ℚ) (660617034246,663345163286), powerIntervalFromScaled (178156847335543017/1000000000000000000:ℚ) (786561386686,789600619728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (461542740407,468287765460), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (2161629763/2141456000:ℚ) (10199813925933,10200770354857), powerIntervalFromScaled (3248564801/3212184000:ℚ) (10240478797844,10241632167992)⟩,⟨powerIntervalFromScaled (2535922008882063/50000000000000000:ℚ) (123452654569,124278236286), powerIntervalFromScaled (31371543707810369/500000000000000000:ℚ) (168924210301,169973016622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37350239243/51394944000:ℚ) (5082890343606,5099140876323), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5164544035923,5180666161283)⟩,⟨powerIntervalFromScaled (27840752042427063/50000000000000000:ℚ) (4218857188381,4224383102231), powerIntervalFromScaled (287217722824160369/500000000000000000:ℚ) (4417103218710,4422580766512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9085006311518,9089119480304), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9195868355609,9199505381334)⟩,⟨powerIntervalFromScaled (7746555942172063/50000000000000000:ℚ) (640203605304,642878038224), powerIntervalFromScaled (87111924428560369/500000000000000000:ℚ) (761102171289,764081161506)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (13/64:ℚ) (340767652156,346242781744)⟩ ![
    ⟨⟨powerIntervalFromScaled (3248564801/3212184000:ℚ) (10240478797844,10241632167992), powerIntervalFromScaled (1301873983/1284873600:ℚ) (10281228796822,10282580291905)⟩,⟨powerIntervalFromScaled (537778336294507/10000000000000000:ℚ) (134584019349,135466302317), powerIntervalFromScaled (16303523212405009/250000000000000000:ℚ) (178820776993,179915491696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5164544035923,5180666161283), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5246885510514,5262871990177)⟩,⟨powerIntervalFromScaled (5557486638022507/10000000000000000:ℚ) (4206953668978,4212482043839), powerIntervalFromScaled (143201892260430009/250000000000000000:ℚ) (4398665641709,4404148266282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9195868355609,9199505381334), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9307441013690,9310592506804)⟩,⟨powerIntervalFromScaled (1509766121395507/10000000000000000:ℚ) (616264771170,618874971024), powerIntervalFromScaled (42418784268280009/250000000000000000:ℚ) (731995405296,734903932498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (340767652156,346242781744), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (1301873983/1284873600:ℚ) (10281228796822,10282580291905), powerIntervalFromScaled (543467519/535364000:ℚ) (10322063940493,10323614746093)⟩,⟨powerIntervalFromScaled (3517692071013179/62500000000000000:ℚ) (143926178491,144854959733), powerIntervalFromScaled (33568355652484951/500000000000000000:ℚ) (186645260200,187775677990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5246885510514,5262871990177), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5329915383464,5345758921786)⟩,⟨powerIntervalFromScaled (34629290972931929/62500000000000000:ℚ) (4188222397159,4193754541171), powerIntervalFromScaled (285285519967884951/500000000000000000:ℚ) (4373374851238,4378864248890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9307441013690,9310592506804), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9419724771019,9422381295646)⟩,⟨powerIntervalFromScaled (9150401136306929/62500000000000000:ℚ) (588967019712,591502244355), powerIntervalFromScaled (82257744809084951/500000000000000000:ℚ) (699424466187,702252053868)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (11/64:ℚ) (239139296711,243387808678)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10322063940493,10323614746093), powerIntervalFromScaled (6533850541/6424368000:ℚ) (10362984246456,10364735550019)⟩,⟨powerIntervalFromScaled (29119294650115363/500000000000000000:ℚ) (151357071766,152322175144), powerIntervalFromScaled (68516106599897241/1000000000000000000:ℚ) (192324960083,193480979997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5329915383464,5345758921786), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5413634266844,5429327511208)⟩,⟨powerIntervalFromScaled (275889696590665363/500000000000000000:ℚ) (4162741545976,4168278613249), powerIntervalFromScaled (567730962302797241/1000000000000000000:ℚ) (4341326764252,4346824425914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9419724771019,9422381295646), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9532720110437,9534872184578)⟩,⟨powerIntervalFromScaled (70612462922165363/500000000000000000:ℚ) (558503297737,560952574590), powerIntervalFromScaled (158750023547297241/1000000000000000000:ℚ) (663598158264,666334047959)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (239139296711,243387808678), powerIntervalFromScaled (21/128:ℚ) (216680470119,220632596475)⟩ ![
    ⟨⟨powerIntervalFromScaled (6533850541/6424368000:ℚ) (10362984246456,10364735550019), powerIntervalFromScaled (871996093/856582400:ℚ) (10383476340787,10385328339208)⟩,⟨powerIntervalFromScaled (30855283141195309/500000000000000000:ℚ) (164842886329,165872505667), powerIntervalFromScaled (66956735419550489/1000000000000000000:ℚ) (185908250755,187035327227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5413634266844,5429327511208), powerIntervalFromScaled (77236969321/102789888000:ℚ) (5455752277632,5471367600071)⟩,⟨powerIntervalFromScaled (276553320098045309/500000000000000000:ℚ) (4177508503772,4183042746584), powerIntervalFromScaled (561891733380750489/1000000000000000000:ℚ) (4275674209170,4281187677070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9532720110437,9534872184578), powerIntervalFromScaled (33592475043/34263296000:ℚ) (9589484773664,9591381052455)⟩,⟨powerIntervalFromScaled (70552647478845309/500000000000000000:ℚ) (557806112082,560253392883), powerIntervalFromScaled (149983149021450489/1000000000000000000:ℚ) (610297045645,612891014682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/128:ℚ) (216680470119,220632596475), powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790)⟩ ![
    ⟨⟨powerIntervalFromScaled (871996093/856582400:ℚ) (10383476340787,10385328339208), powerIntervalFromScaled (3273045427/3212184000:ℚ) (10403989732277,10405942723117)⟩,⟨powerIntervalFromScaled (2488608416656429/40000000000000000:ℚ) (166833621140,167872618257), powerIntervalFromScaled (67308627747759093/1000000000000000000:ℚ) (187350140842,188483750141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77236969321/102789888000:ℚ) (5455752277632,5471367600071), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5498042768761,5513578309905)⟩,⟨powerIntervalFromScaled (22058066069504429/40000000000000000:ℚ) (4159097682238,4164635434261), powerIntervalFromScaled (560081034063259093/1000000000000000000:ℚ) (4255381301398,4260899346751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33592475043/34263296000:ℚ) (9589484773664,9591381052455), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9646427512397,9648065608134)⟩,⟨powerIntervalFromScaled (5520116876588429/40000000000000000:ℚ) (539824257798,542219593535), powerIntervalFromScaled (146707784460059093/1000000000000000000:ℚ) (590754804187,593294997044)⟩⟩]))

private theorem secondLRRLRLChecked : secondLRRLRL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) false)=true :=
  by decide +kernel

private def secondLRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790), powerIntervalFromScaled (9/64:ℚ) (156276103833,159371973237)⟩ ![
    ⟨⟨powerIntervalFromScaled (3273045427/3212184000:ℚ) (10403989732277,10405942723117), powerIntervalFromScaled (2186110389/2141456000:ℚ) (10445080415495,10447236284785)⟩,⟨powerIntervalFromScaled (6051980167020849/100000000000000000:ℚ) (160176105932,161183597009), powerIntervalFromScaled (69667926819156423/1000000000000000000:ℚ) (197109356899,198286744591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5498042768761,5513578309905), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5583141493415,5598511865759)⟩,⟨powerIntervalFromScaled (54539224357280849/100000000000000000:ℚ) (4091913764033,4097463269215), powerIntervalFromScaled (560262623170756423/1000000000000000000:ℚ) (4257415009906,4262932603122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9646427512397,9648065608134), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9760847454984,9761961998683)⟩,⟨powerIntervalFromScaled (12904723028040849/100000000000000000:ℚ) (488992916760,491236379246), powerIntervalFromScaled (145424148807156423/1000000000000000000:ℚ) (583152048535,585671056284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (156276103833,159371973237), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (2186110389/2141456000:ℚ) (10445080415495,10447236284785), powerIntervalFromScaled (164264287/160609200:ℚ) (10486256313619,10488616254393)⟩,⟨powerIntervalFromScaled (60856156510736747/1000000000000000000:ℚ) (161489959266,162503700881), powerIntervalFromScaled (6945295681263667/100000000000000000:ℚ) (196213554306,197386954812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5583141493415,5598511865759), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5668931041155,5684128723115)⟩,⟨powerIntervalFromScaled (541304909638536747/1000000000000000000:ℚ) (4046794438179,4052350899271), powerIntervalFromScaled (55564684902063667/100000000000000000:ℚ) (4205817718981,4211346326029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9760847454984,9761961998683), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875980413942,9876561786453)⟩,⟨powerIntervalFromScaled (122061603304736747/1000000000000000000:ℚ) (450482739724,452605827159), powerIntervalFromScaled (13787625286373667/100000000000000000:ℚ) (539094097729,541487305170)⟩⟩])

private theorem secondLRRLRRChecked : secondLRRLRR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) true)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split secondLRRLRL secondLRRLRR

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRRLRLChecked secondLRRLRRChecked

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (7/64:ℚ) (91728924171,93781488014)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10486256313619,10488616254393), powerIntervalFromScaled (6582811793/6424368000:ℚ) (10527517444130,10530082651277)⟩,⟨powerIntervalFromScaled (15166064431454207/250000000000000000:ℚ) (160739950493,161750126013), powerIntervalFromScaled (68720189588260501/1000000000000000000:ℚ) (193169915870,194329722530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5668931041155,5684128723115), powerIntervalFromScaled (39604897763/51394944000:ℚ) (5755412008524,5770429422832)⟩,⟨powerIntervalFromScaled (134157395142579207/250000000000000000:ℚ) (3995382005547,4000945462329), powerIntervalFromScaled (550452716834660501/1000000000000000000:ℚ) (4147997751296,4153537559350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875980413942,9876561786453), powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991826862700,9991865399553)⟩,⟨powerIntervalFromScaled (28621495724554207/250000000000000000:ℚ) (409886267000,411877019099), powerIntervalFromScaled (129747779555960501/1000000000000000000:ℚ) (492910590736,495166034149)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/64:ℚ) (91728924171,93781488014), powerIntervalFromScaled (3/32:ℚ) (66157503121,67742215052)⟩ ![
    ⟨⟨powerIntervalFromScaled (6582811793/6424368000:ℚ) (10527517444130,10530082651277), powerIntervalFromScaled (1099175351/1070728000:ℚ) (10568863824478,10571635494741)⟩,⟨powerIntervalFromScaled (29975402952024617/500000000000000000:ℚ) (157961395520,158958313067), powerIntervalFromScaled (67477740117547951/1000000000000000000:ℚ) (188044357411,189181105987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39604897763/51394944000:ℚ) (5755412008524,5770429422832), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5842584988317,5857414502331)⟩,⟨powerIntervalFromScaled (265686452572524617/500000000000000000:ℚ) (3937829826515,3943399923606), powerIntervalFromScaled (544688283678147951/1000000000000000000:ℚ) (4084131418995,4089682178034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991826862700,9991865399553), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10107873263993,10108387272398)⟩,⟨powerIntervalFromScaled (53137814069174617/500000000000000000:ℚ) (367305847126,369151200027), powerIntervalFromScaled (121046798260547951/1000000000000000000:ℚ) (444973369855,447078836141)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (66157503121,67742215052), powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652)⟩ ![
    ⟨⟨powerIntervalFromScaled (1099175351/1070728000:ℚ) (10568863824478,10571635494741), powerIntervalFromScaled (1654883183/1606092000:ℚ) (10651812404350,10655000598474)⟩,⟨powerIntervalFromScaled (13637679575850253/250000000000000000:ℚ) (137444609665,138341232447), powerIntervalFromScaled (16911325777927679/250000000000000000:ℚ) (188733027458,189872886370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5842584988317,5857414502331), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6019009337898,6033439933439)⟩,⟨powerIntervalFromScaled (129176696201725253/250000000000000000:ℚ) (3778687044035,3784268803637), powerIntervalFromScaled (135068296681952679/250000000000000000:ℚ) (4035430890862,4040988983908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10107873263993,10108387272398), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10342003440609,10343651847816)⟩,⟨powerIntervalFromScaled (21421398342300253/250000000000000000:ℚ) (267409549358,268882436717), powerIntervalFromScaled (28436089790052679/250000000000000000:ℚ) (405978715810,407956416546)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654883183/1606092000:ℚ) (10651812404350,10655000598474), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (10541498042798653/250000000000000000:ℚ) (94034170954,94702108032), powerIntervalFromScaled (31254379782612769/500000000000000000:ℚ) (167995151763,169039603766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6019009337898,6033439933439), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (121267557603523653/250000000000000000:ℚ) (3442681612744,3448254051057), powerIntervalFromScaled (262894533105212769/500000000000000000:ℚ) (3876990618362,3882566347583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10342003440609,10343651847816), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (10541498042798653/250000000000000000:ℚ) (94034170954,94702108032), powerIntervalFromScaled (46744827969662769/500000000000000000:ℚ) (304070144295,305685385044)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (1679363809/1606092000:ℚ) (10987020187821,10991922715964)⟩,⟨powerIntervalFromScaled (71244321009/2500000000000:ℚ) (52782848375,53204351043), powerIntervalFromScaled (12265943516101347/250000000000000000:ℚ) (117562418513,118357385480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (10676263307/12848736000:ℚ) (6752503299757,6765022048488)⟩,⟨powerIntervalFromScaled (563984743939/1250000000000:ℚ) (3094180591117,3099690656732), powerIntervalFromScaled (123229580079676347/250000000000000000:ℚ) (3525093781906,3530672932824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (4539606761/4282912000:ℚ) (11306777998508,11313361277671)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12265943516101347/250000000000000000:ℚ) (117562418513,118357385480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679363809/1606092000:ℚ) (10987020187821,10991922715964), powerIntervalFromScaled (845802061/803046000:ℚ) (11156674086984,11162462930484)⟩,⟨powerIntervalFromScaled (3650505348022321/250000000000000000:ℚ) (19700013579,19887035390), powerIntervalFromScaled (10751364591095793/250000000000000000:ℚ) (96806479091,97489811848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/12848736000:ℚ) (6752503299757,6765022048488), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7135991458685,7147358641319)⟩,⟨powerIntervalFromScaled (104028112577147321/250000000000000000:ℚ) (2746261272952,2751649546725), powerIntervalFromScaled (116614286792695793/250000000000000000:ℚ) (3249754073248,3255298964482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4539606761/4282912000:ℚ) (11306777998508,11313361277671), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11806163514296,11815457481677)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12674358431802679/250000000000000000:ℚ) (123377297756,124202490554)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11156674086984,11162462930484), powerIntervalFromScaled (113589629/107072800:ℚ) (11327696116797,11334390863223)⟩,⟨powerIntervalFromScaled (797991531556333/100000000000000000:ℚ) (8085086531,8172874517), powerIntervalFromScaled (22500223499734637/500000000000000000:ℚ) (103497763250,104217762892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7135991458685,7147358641319), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7530687332674,7540768100785)⟩,⟨powerIntervalFromScaled (38734219155936333/100000000000000000:ℚ) (2471036004696,2476280868448), powerIntervalFromScaled (223534354914684637/500000000000000000:ℚ) (3052634997802,3058133779658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11806163514296,11815457481677), powerIntervalFromScaled (4727494971/4282912000:ℚ) (12316915457108,12329085935741)⟩,⟨powerIntervalFromScaled (9974247865865363/500000000000000000:ℚ) (31201851561,31476104512), powerIntervalFromScaled (9148959193623667/100000000000000000:ℚ) (294530846506,296109728884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (113589629/107072800:ℚ) (11327696116797,11334390863223), powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343)⟩,⟨powerIntervalFromScaled (4674818739265049/500000000000000000:ℚ) (10211419852,10318640800), powerIntervalFromScaled (2217304675359559/40000000000000000:ℚ) (140732215367,141645206565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7530687332674,7540768100785), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283)⟩,⟨powerIntervalFromScaled (182796134342265049/500000000000000000:ℚ) (2269272121908,2274382545808), powerIntervalFromScaled (17405339811851559/40000000000000000:ℚ) (2933280297832,2938741849260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4727494971/4282912000:ℚ) (12316915457108,12329085935741), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970)⟩,⟨powerIntervalFromScaled (1739572685884441/40000000000000000:ℚ) (98416129209,99108345175), powerIntervalFromScaled (62653518092084951/500000000000000000:ℚ) (468247723949,470426938782)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343), powerIntervalFromScaled (1148136603/1070728000:ℚ) (11586796779084,11594887359461)⟩,⟨powerIntervalFromScaled (1115216115394121/40000000000000000:ℚ) (51106242124,51516878240), powerIntervalFromScaled (55265764493641117/1000000000000000000:ℚ) (140108296002,141018189899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8143820234847,8151711487931)⟩,⟨powerIntervalFromScaled (14887919601514121/40000000000000000:ℚ) (2329964961644,2335118584382), powerIntervalFromScaled (411611987767941117/1000000000000000000:ℚ) (2702594649211,2707963077474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13104410262765,13121212292332)⟩,⟨powerIntervalFromScaled (78631394460558883/1000000000000000000:ℚ) (235603506036,236946710586), powerIntervalFromScaled (4990083616089879/40000000000000000:ℚ) (465194403826,467364045960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1148136603/1070728000:ℚ) (11586796779084,11594887359461), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11673848903385,11682414680434)⟩,⟨powerIntervalFromScaled (36055080376810723/1000000000000000000:ℚ) (74655931772,75212543168), powerIntervalFromScaled (65910210075976809/1000000000000000000:ℚ) (181641314877,182748958647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8143820234847,8151711487931), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8353838312127,8360928841357)⟩,⟨powerIntervalFromScaled (368203664284510723/1000000000000000000:ℚ) (2293203832395,2298331580578), powerIntervalFromScaled (410207864499676809/1000000000000000000:ℚ) (2689016997964,2694379038091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13104410262765,13121212292332), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13372618684605,13391050360234)⟩,⟨powerIntervalFromScaled (85851138292123191/1000000000000000000:ℚ) (268171385583,269647305621), powerIntervalFromScaled (134808487603189277/1000000000000000000:ℚ) (521507970507,523849458004)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11673848903385,11682414680434), powerIntervalFromScaled (2308513519/2141456000:ℚ) (11717503522836,11726308766020)⟩,⟨powerIntervalFromScaled (3177403068654411/62500000000000000:ℚ) (123883448276,124711251994), powerIntervalFromScaled (67712136775523839/1000000000000000000:ℚ) (189007934023,190149033465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8353838312127,8360928841357), powerIntervalFromScaled (47496202583/51394944000:ℚ) (8459907239469,8466583896909)⟩,⟨powerIntervalFromScaled (23550683500598161/62500000000000000:ℚ) (2372652639999,2377835204991), powerIntervalFromScaled (399713195901323839/1000000000000000000:ℚ) (2588234922194,2593546257626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13372618684605,13391050360234), powerIntervalFromScaled (19755476829/17131648000:ℚ) (13507795256851,13527058025538)⟩,⟨powerIntervalFromScaled (102164841346476161/1000000000000000000:ℚ) (346558131039,348329964213), powerIntervalFromScaled (8077279803333089/62500000000000000:ℚ) (490050247099,492296947774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (2308513519/2141456000:ℚ) (11717503522836,11726308766020), powerIntervalFromScaled (693778087/642436800:ℚ) (11761243869401,11770289826296)⟩,⟨powerIntervalFromScaled (3554861690043563/62500000000000000:ℚ) (146173328625,147113154249), powerIntervalFromScaled (3721211485142821/50000000000000000:ℚ) (217261018946,218526512749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47496202583/51394944000:ℚ) (8459907239469,8466583896909), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8566683433410,8572937148410)⟩,⟨powerIntervalFromScaled (23538315926831063/62500000000000000:ℚ) (2370816359443,2375997703580), powerIntervalFromScaled (20009192901977821/50000000000000000:ℚ) (2592728202813,2598041924016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19755476829/17131648000:ℚ) (13507795256851,13527058025538), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13643687237204,13663791999436)⟩,⟨powerIntervalFromScaled (5230247184932179/50000000000000000:ℚ) (358826914790,360642443957), powerIntervalFromScaled (8279526892081437/62500000000000000:ℚ) (508242806044,510544686019)⟩⟩])

private theorem secondRLRLRLChecked : secondRLRLRL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11761243869401,11770289826296), powerIntervalFromScaled (6950021183/6424368000:ℚ) (11805069959736,11814357879694)⟩,⟨powerIntervalFromScaled (1269605976600571/20000000000000000:ℚ) (171857811285,172920315916), powerIntervalFromScaled (20425273254515549/250000000000000000:ℚ) (249284944349,250684685712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8566683433410,8572937148410), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8674167396257,8679989050388)⟩,⟨powerIntervalFromScaled (7538343635212571/20000000000000000:ℚ) (2373638758672,2378821978396), powerIntervalFromScaled (100289284154290549/250000000000000000:ℚ) (2602027767891,2607346389314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13643687237204,13663791999436), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13780294999095,13801252695528)⟩,⟨powerIntervalFromScaled (26635810940559451/250000000000000000:ℚ) (368669935531,370520058466), powerIntervalFromScaled (2704183655067429/20000000000000000:ℚ) (523794313375,526142575275)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484), powerIntervalFromScaled (47/128:ℚ) (1195535077910,1207573139510)⟩ ![
    ⟨⟨powerIntervalFromScaled (6950021183/6424368000:ℚ) (11805069959736,11814357879694), powerIntervalFromScaled (13912282679/12848736000:ℚ) (11827015164013,11836424534566)⟩,⟨powerIntervalFromScaled (36429013002365181/500000000000000000:ℚ) (210555777978,211792285258), powerIntervalFromScaled (8335981939580319/100000000000000000:ℚ) (256780397572,258210623888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8674167396257,8679989050388), powerIntervalFromScaled (96401566741/102789888000:ℚ) (8728174947278,8733777136695)⟩,⟨powerIntervalFromScaled (191561382895915181/500000000000000000:ℚ) (2431463742034,2436684275954), powerIntervalFromScaled (39645007574370319/100000000000000000:ℚ) (2557151843015,2562446349151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13780294999095,13801252695528), powerIntervalFromScaled (39980674183/34263296000:ℚ) (13848867414386,13870255693176)⟩,⟨powerIntervalFromScaled (11416268454009681/100000000000000000:ℚ) (408181356350,410166420989), powerIntervalFromScaled (65262544928134819/500000000000000000:ℚ) (497269281281,499537998671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1195535077910,1207573139510), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (13912282679/12848736000:ℚ) (11827015164013,11836424534566), powerIntervalFromScaled (290094229/267682000:ℚ) (11848981810466,11858512944618)⟩,⟨powerIntervalFromScaled (7665800073903279/100000000000000000:ℚ) (226940364738,228247148462), powerIntervalFromScaled (17470203158467717/200000000000000000:ℚ) (275105466540,276608839048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96401566741/102789888000:ℚ) (8728174947278,8733777136695), powerIntervalFromScaled (355453673/377904000:ℚ) (8782359627713,8787740054991)⟩,⟨powerIntervalFromScaled (38373528970173279/100000000000000000:ℚ) (2437195598092,2442419716235), powerIntervalFromScaled (79447007493167717/200000000000000000:ℚ) (2564618016424,2569916617026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39980674183/34263296000:ℚ) (13848867414386,13870255693176), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13917618914389,13939440525693)⟩,⟨powerIntervalFromScaled (22966841848992283/200000000000000000:ℚ) (411725189211,413722063728), powerIntervalFromScaled (13143475736846721/100000000000000000:ℚ) (502385793530,504670018648)⟩⟩]))

private theorem secondRLRLRRChecked : secondRLRLRR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split secondRLRLRL secondRLRLRR

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLRLChecked secondRLRLRRChecked

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (49/128:ℚ) (1305962041170,1318562417062)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11848981810466,11858512944618), powerIntervalFromScaled (2787352661/2569747200:ℚ) (11870969901169,11880623112146)⟩,⟨powerIntervalFromScaled (40300356553489041/500000000000000000:ℚ) (244352102659,245731594888), powerIntervalFromScaled (45742392081532339/500000000000000000:ℚ) (294508033864,296086828735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8782359627713,8787740054991), powerIntervalFromScaled (96965231371/102789888000:ℚ) (8836721499623,8841877861428)⟩,⟨powerIntervalFromScaled (192237619089389041/500000000000000000:ℚ) (2444125648481,2449354072782), powerIntervalFromScaled (199073501219182339/500000000000000000:ℚ) (2573300967224,2578604288096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13917618914389,13939440525693), powerIntervalFromScaled (40168562393/34263296000:ℚ) (13986549545344,14008807244299)⟩,⟨powerIntervalFromScaled (57689463114617661/500000000000000000:ℚ) (414607046666,416613490777), powerIntervalFromScaled (66108850054160959/500000000000000000:ℚ) (506802993199,509100542695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1305962041170,1318562417062), powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463)⟩ ![
    ⟨⟨powerIntervalFromScaled (2787352661/2569747200:ℚ) (11870969901169,11880623112146), powerIntervalFromScaled (6974501809/6424368000:ℚ) (11892979438194,11902755039443)⟩,⟨powerIntervalFromScaled (8468652947639973/100000000000000000:ℚ) (262826693109,264281267196), powerIntervalFromScaled (95761452927716047/1000000000000000000:ℚ) (315023338663,316679765593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96965231371/102789888000:ℚ) (8836721499623,8841877861428), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8891260624910,8896190612012)⟩,⟨powerIntervalFromScaled (38534297221949973/100000000000000000:ℚ) (2452260541333,2457493982409), powerIntervalFromScaled (399186293082316047/1000000000000000000:ℚ) (2583207701521,2588516353648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40168562393/34263296000:ℚ) (13986549545344,14008807244299), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14055659353393,14078355900107)⟩,⟨powerIntervalFromScaled (115796511489783953/1000000000000000000:ℚ) (416820678312,418834452373), powerIntervalFromScaled (13287355659000027/100000000000000000:ℚ) (510512755413,512821450047)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463), powerIntervalFromScaled (51/128:ℚ) (1421554903299,1434696489366)⟩ ![
    ⟨⟨powerIntervalFromScaled (6974501809/6424368000:ℚ) (11892979438194,11902755039443), powerIntervalFromScaled (273749881/251936000:ℚ) (11915010423613,11924908728803)⟩,⟨powerIntervalFromScaled (44457904776995967/500000000000000000:ℚ) (282400045782,283932010850), powerIntervalFromScaled (50090672294957227/500000000000000000:ℚ) (336686826927,338423023934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8891260624910,8896190612012), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8945977065319,8950678362602)⟩,⟨powerIntervalFromScaled (193169423087045967/500000000000000000:ℚ) (2461607433688,2466846588422), powerIntervalFromScaled (200176612959157227/500000000000000000:ℚ) (2594345723923,2599660301077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14055659353393,14078355900107), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14124948384586,14148086544125)⟩,⟨powerIntervalFromScaled (58043323464992773/500000000000000000:ℚ) (418360924567,420379788252), powerIntervalFromScaled (66700985989104033/500000000000000000:ℚ) (513507985706,515825648893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1421554903299,1434696489366), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (273749881/251936000:ℚ) (11915010423613,11924908728803), powerIntervalFromScaled (3493371061/3212184000:ℚ) (11937062859495,11947084182515)⟩,⟨powerIntervalFromScaled (93288906638624931/1000000000000000000:ℚ) (303108263908,304719859413), powerIntervalFromScaled (104744775958672699/1000000000000000000:ℚ) (359534136573,361352164875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8945977065319,8950678362602), powerIntervalFromScaled (24452682079/25697472000:ℚ) (9000870882437,9005341168917)⟩,⟨powerIntervalFromScaled (387463207998424931/1000000000000000000:ℚ) (2472173995418,2477419544529), powerIntervalFromScaled (401648111788072699/1000000000000000000:ℚ) (2606723040126,2612044116457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14124948384586,14148086544125), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14194416684873,14217999227257)⟩,⟨powerIntervalFromScaled (116249020138627301/1000000000000000000:ℚ) (419223714445,421245425379), powerIntervalFromScaled (133802597835575069/1000000000000000000:ℚ) (515782615137,518107071434)⟩⟩]))

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (53/128:ℚ) (1542338529397,1555998051832)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (11937062859495,11947084182515), powerIntervalFromScaled (13985724557/12848736000:ℚ) (11959136747908,11969281402870)⟩,⟨powerIntervalFromScaled (48903083930252329/500000000000000000:ℚ) (324987631192,326681021592), powerIntervalFromScaled (13681507294692851/125000000000000000:ℚ) (383601084134,385502923105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (9000870882437,9005341168917), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9055942137694,9060179086529)⟩,⟨powerIntervalFromScaled (194358199747302329/500000000000000000:ℚ) (2483968412427,2489221018016), powerIntervalFromScaled (50383907007917851/125000000000000000:ℚ) (2620348158835,2625676286441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14194416684873,14217999227257), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14264064300113,14288094000301)⟩,⟨powerIntervalFromScaled (14535415522532149/125000000000000000:ℚ) (419406066278,421428378636), powerIntervalFromScaled (67037545941297671/500000000000000000:ℚ) (517331597842,519660671389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1542338529397,1555998051832), powerIntervalFromScaled (27/64:ℚ) (1604684416796,1618593519617)⟩ ![
    ⟨⟨powerIntervalFromScaled (13985724557/12848736000:ℚ) (11959136747908,11969281402870), powerIntervalFromScaled (466598829/428291200:ℚ) (11981232090919,11991500392153)⟩,⟨powerIntervalFromScaled (102467934406270293/1000000000000000000:ℚ) (348074600266,349851869775), powerIntervalFromScaled (114303497822889473/1000000000000000000:ℚ) (408923652898,410911195114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9055942137694,9060179086529), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9111190892364,9115192170869)⟩,⟨powerIntervalFromScaled (390098756534670293/1000000000000000000:ℚ) (2496999389105,2502259692186), powerIntervalFromScaled (404622958844289473/1000000000000000000:ℚ) (2635230093046,2640565799529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14264064300113,14288094000301), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14333891276066,14358370913954)⟩,⟨powerIntervalFromScaled (116189257397610527/1000000000000000000:ℚ) (418906091355,420926754431), powerIntervalFromScaled (134219117773829707/1000000000000000000:ℚ) (518150910989,520482423913)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1604684416796,1618593519617), powerIntervalFromScaled (55/128:ℚ) (1668336940403,1682489020761)⟩ ![
    ⟨⟨powerIntervalFromScaled (466598829/428291200:ℚ) (11981232090919,11991500392153), powerIntervalFromScaled (14010205183/12848736000:ℚ) (12003348890591,12013741152651)⟩,⟨powerIntervalFromScaled (26818635433142031/250000000000000000:ℚ) (372405782453,374268929899), powerIntervalFromScaled (119299395290297209/1000000000000000000:ℚ) (435537982314,437613028678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9111190892364,9115192170869), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9166617207569,9170380477229)⟩,⟨powerIntervalFromScaled (97902652318692031/250000000000000000:ℚ) (2511276150103,2516544768114), powerIntervalFromScaled (406303515145797209/1000000000000000000:ℚ) (2651378360681,2656722146693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14333891276066,14358370913954), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14403897658402,14428830018808)⟩,⟨powerIntervalFromScaled (115966523224402791/1000000000000000000:ℚ) (417723000515,419739757278), powerIntervalFromScaled (33558586220782969/250000000000000000:ℚ) (518237557077,520569327861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1668336940403,1682489020761), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (14010205183/12848736000:ℚ) (12003348890591,12013741152651), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12025487148989,12036003686647)⟩,⟨powerIntervalFromScaled (112226319767605907/1000000000000000000:ℚ) (398017938665,399968872437), powerIntervalFromScaled (3111001169309219/25000000000000000:ℚ) (463480358519,465644613468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9166617207569,9170380477229), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9222221144275,9225744060756)⟩,⟨powerIntervalFromScaled (393252282356705907/1000000000000000000:ℚ) (2526808441423,2532085965721), powerIntervalFromScaled (10202830376864219/25000000000000000:ℚ) (2668802984640,2674155321407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14403897658402,14428830018808), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14474083492694,14499471365353)⟩,⟨powerIntervalFromScaled (2890370750218281/25000000000000000:ℚ) (415857113720,417867699355), powerIntervalFromScaled (134120448102994093/1000000000000000000:ℚ) (517589568614,519919410442)⟩⟩]))

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (57/128:ℚ) (1799573372070,1814190588058)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12025487148989,12036003686647), powerIntervalFromScaled (4678228603/4282912000:ℚ) (12047646868173,12058287996423)⟩,⟨powerIntervalFromScaled (117323593101770783/1000000000000000000:ℚ) (424947971292,426988504386), powerIntervalFromScaled (64862871762906301/500000000000000000:ℚ) (492787205832,495042272637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9222221144275,9225744060756), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9278002763295,9281282976459)⟩,⟨powerIntervalFromScaled (395024095098170783/1000000000000000000:ℚ) (2543606530845,2548893524183), powerIntervalFromScaled (205026171998606301/500000000000000000:ℚ) (2687514492265,2692875819096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14474083492694,14499471365353), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14544448824424,14570295003976)⟩,⟨powerIntervalFromScaled (57566945422343699/500000000000000000:ℚ) (413309872696,415312013152), powerIntervalFromScaled (133877107653529217/1000000000000000000:ℚ) (516206015172,518531734253)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1799573372070,1814190588058), powerIntervalFromScaled (29/64:ℚ) (1867162905251,1882001782658)⟩ ![
    ⟨⟨powerIntervalFromScaled (4678228603/4282912000:ℚ) (12047646868173,12058287996423), powerIntervalFromScaled (7023463061/6424368000:ℚ) (12069828050204,12080594084259)⟩,⟨powerIntervalFromScaled (12256668116906183/100000000000000000:ℚ) (453232916955,455364762107), powerIntervalFromScaled (67578386105630001/500000000000000000:ℚ) (523495079139,525842455277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9278002763295,9281282976459), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9333962125289,9336997279209)⟩,⟨powerIntervalFromScaled (39692636167406183/100000000000000000:ℚ) (2561681207728,2566978201719), powerIntervalFromScaled (206060591349530001/500000000000000000:ℚ) (2707523914234,2712894636024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14544448824424,14570295003976), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14614993698978,14641300984962)⟩,⟨powerIntervalFromScaled (57261711706919999/500000000000000000:ℚ) (410083856771,412075267317), powerIntervalFromScaled (13350400890123817/100000000000000000:ℚ) (514087012871,516406406756)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1867162905251,1882001782658), powerIntervalFromScaled (59/128:ℚ) (1936070327851,1951123270268)⟩ ![
    ⟨⟨powerIntervalFromScaled (7023463061/6424368000:ℚ) (12069828050204,12080594084259), powerIntervalFromScaled (2811833287/2569747200:ℚ) (12092030697139,12102921952434)⟩,⟨powerIntervalFromScaled (127955898418850019/1000000000000000000:ℚ) (482909940016,485134704929), powerIntervalFromScaled (35183353761113023/250000000000000000:ℚ) (555640657017,558081729631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9333962125289,9336997279209), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9390099290768,9392887023736)⟩,⟨powerIntervalFromScaled (398959391288650019/1000000000000000000:ℚ) (2581043782212,2586351274767), powerIntervalFromScaled (103580001883988023/250000000000000000:ℚ) (2728842782941,2734223267652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14614993698978,14641300984962), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14685718161652,14712489358495)⟩,⟨powerIntervalFromScaled (28445787458236977/250000000000000000:ℚ) (406182802055,408161185858), powerIntervalFromScaled (133000842187249981/1000000000000000000:ℚ) (511233736370,513544592259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1936070327851,1951123270268), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (2811833287/2569747200:ℚ) (12092030697139,12102921952434), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12114254811036,12125271603223)⟩,⟨powerIntervalFromScaled (133491554479129419/1000000000000000000:ℚ) (514016326735,516335509395), powerIntervalFromScaled (36613987485017317/250000000000000000:ℚ) (589260735547,591796776985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9390099290768,9392887023736), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9446414320091,9448952264634)⟩,⟨powerIntervalFromScaled (401123488338029419/1000000000000000000:ℚ) (2601706083814,2607024536576), powerIntervalFromScaled (104162272644292317/250000000000000000:ℚ) (2751483130337,2756873706468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14685718161652,14712489358495), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14756622257648,14783860174657)⟩,⟨powerIntervalFromScaled (28228199127807683/250000000000000000:ℚ) (401611624182,403574670919), powerIntervalFromScaled (132367302664270581/1000000000000000000:ℚ) (507648433461,509948526514)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12114254811036,12125271603223), powerIntervalFromScaled (7047943687/6424368000:ℚ) (12158767447932,12170036261744)⟩,⟨powerIntervalFromScaled (136934632026987341/1000000000000000000:ℚ) (533676274370,536053642615), powerIntervalFromScaled (321128690351429/2000000000000000:ℚ) (674806873371,677571760827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9446414320091,9448952264634), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9559578210954,9561609453231)⟩,⟨powerIntervalFromScaled (397777312878287341/1000000000000000000:ℚ) (2569779962002,2575081374134), powerIntervalFromScaled (854696788540429/2000000000000000:ℚ) (2856256979087,2861690610715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14756622257648,14783860174657), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14898969529962,14927149334699)⟩,⟨powerIntervalFromScaled (207344798970971/2000000000000000:ℚ) (354121907622,355920756323), powerIntervalFromScaled (138776675268512659/1000000000000000000:ℚ) (544291306199,546699630015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (7047943687/6424368000:ℚ) (12158767447932,12170036261744), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (148736502285326867/1000000000000000000:ℚ) (602834918679,605408467503), powerIntervalFromScaled (173039278085209063/1000000000000000000:ℚ) (753487113912,756447835391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9559578210954,9561609453231), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (402728382183726867/1000000000000000000:ℚ) (2617063411721,2622389849260), powerIntervalFromScaled (432958201783009063/1000000000000000000:ℚ) (2911692337441,2917146376584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14898969529962,14927149334699), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (100980930117790937/1000000000000000000:ℚ) (340655100441,342405675460), powerIntervalFromScaled (136891576289073133/1000000000000000000:ℚ) (533428964639,535805607874)⟩⟩])

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (2357474771/2141456000:ℚ) (12248050415579,12259827070146)⟩,⟨powerIntervalFromScaled (161128895918557409/1000000000000000000:ℚ) (678306911507,681080795589), powerIntervalFromScaled (186103094981330409/1000000000000000000:ℚ) (838813192882,841972185087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9788042998059,9789032173855)⟩,⟨powerIntervalFromScaled (408208385547657409/1000000000000000000:ℚ) (2669720345098,2675073127246), powerIntervalFromScaled (439094264936230409/1000000000000000000:ℚ) (2972719019859,2978193674158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15185821653236,15215919158866)⟩,⟨powerIntervalFromScaled (97763894858169591/1000000000000000000:ℚ) (324780618425,326473245673), powerIntervalFromScaled (134480312953442591/1000000000000000000:ℚ) (519637822543,521973757482)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (2357474771/2141456000:ℚ) (12248050415579,12259827070146), powerIntervalFromScaled (208372489/188952000:ℚ) (12292820779095,12304853256299)⟩,⟨powerIntervalFromScaled (174114098822319273/1000000000000000000:ℚ) (760395604668,763372904706), powerIntervalFromScaled (49939455078262401/250000000000000000:ℚ) (931084290691,934442856378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9788042998059,9789032173855), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903344847025,9903798567467)⟩,⟨powerIntervalFromScaled (414219567705519273/1000000000000000000:ℚ) (2727867789792,2733247833537), powerIntervalFromScaled (111439640516262401/250000000000000000:ℚ) (3039458591826,3044953616353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15185821653236,15215919158866), powerIntervalFromScaled (616963241/503872000:ℚ) (15330327219441,15361400615549)⟩,⟨powerIntervalFromScaled (23504825863162599/250000000000000000:ℚ) (306612622025,308237475750), powerIntervalFromScaled (131540637102680727/1000000000000000000:ℚ) (502982417617,505268445877)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (208372489/188952000:ℚ) (12292820779095,12304853256299), powerIntervalFromScaled (592428771/535364000:ℚ) (12382619347245,12395167282984)⟩,⟨powerIntervalFromScaled (18317427196446059/100000000000000000:ℚ) (819428649970,822543807882), powerIntervalFromScaled (233333457864788269/1000000000000000000:ℚ) (1170685012346,1174499857804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903344847025,9903798567467), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10135443559366,10136089820227)⟩,⟨powerIntervalFromScaled (40908201824016059/100000000000000000:ℚ) (2678146137868,2683502988411), powerIntervalFromScaled (472281051071788269/1000000000000000000:ℚ) (3309734714560,3315289984441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15330327219441,15361400615549), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15621499138388,15654558587779)⟩,⟨powerIntervalFromScaled (70417186169811731/1000000000000000000:ℚ) (200241833121,201433114772), powerIntervalFromScaled (14276485851503941/100000000000000000:ℚ) (567502679049,569977603011)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12382619347245,12395167282984), powerIntervalFromScaled (3566812939/3212184000:ℚ) (12472761812229,12485830302491)⟩,⟨powerIntervalFromScaled (212110997215768637/1000000000000000000:ℚ) (1017182357166,1020714563046), powerIntervalFromScaled (264827291417050773/1000000000000000000:ℚ) (1410864687578,1415061617792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10135443559366,10136089820227), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10369907650641,10371692953132)⟩,⟨powerIntervalFromScaled (423524732151668637/1000000000000000000:ℚ) (2818668962870,2824087830329), powerIntervalFromScaled (489544870204950773/1000000000000000000:ℚ) (3489592650091,3495169271740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15621499138388,15654558587779), powerIntervalFromScaled (10676263307/8565824000:ℚ) (15915554459472,15950645913356)⟩,⟨powerIntervalFromScaled (59060687697249227/1000000000000000000:ℚ) (154516731722,155497109375), powerIntervalFromScaled (134370563870731363/1000000000000000000:ℚ) (519012884637,521346961825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (3566812939/3212184000:ℚ) (12472761812229,12485830302491), powerIntervalFromScaled (894763313/803046000:ℚ) (12563248304112,12576842458814)⟩,⟨powerIntervalFromScaled (243453127536843613/1000000000000000000:ℚ) (1246283799464,1250226327850), powerIntervalFromScaled (298722199684007793/1000000000000000000:ℚ) (1684919316888,1689476548572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10369907650641,10371692953132), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10607194204432,10610157965661)⟩,⟨powerIntervalFromScaled (440121576852143613/1000000000000000000:ℚ) (2982975939873,2988453871361), powerIntervalFromScaled (509007615842807793/1000000000000000000:ℚ) (3695992219456,3701576052001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (15915554459472,15950645913356), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16212495987365,16249665700818)⟩,⟨powerIntervalFromScaled (45557065040292207/1000000000000000000:ℚ) (105390183991,106120432124), powerIntervalFromScaled (123829196663556387/1000000000000000000:ℚ) (460130874983,462284574749)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12563248304112,12576842458814), powerIntervalFromScaled (239419571/214145600:ℚ) (12654078952563,12668203895513)⟩,⟨powerIntervalFromScaled (69304134960227681/250000000000000000:ℚ) (1509219401009,1513554199271), powerIntervalFromScaled (167515977715000371/500000000000000000:ℚ) (1995301904204,2000185634831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10607194204432,10610157965661), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10847306551765,10851488542606)⟩,⟨powerIntervalFromScaled (114722018782902681/250000000000000000:ℚ) (3172329048766,3177858055171), powerIntervalFromScaled (265318682699000371/500000000000000000:ℚ) (3929798281370,3935369204125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16212495987365,16249665700818), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16512326504860,16551621034726)⟩,⟨powerIntervalFromScaled (14946406447649629/500000000000000000:ℚ) (56635219306,57081386302), powerIntervalFromScaled (27781293520097319/250000000000000000:ℚ) (392275214612,394206689128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (239419571/214145600:ℚ) (12654078952563,12668203895513), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12745253886857,12759914755717)⟩,⟨powerIntervalFromScaled (62683278154258551/200000000000000000:ℚ) (1808492974391,1813189786538), powerIntervalFromScaled (9344243265595549/25000000000000000:ℚ) (2344481672239,2349645269425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10847306551765,10851488542606), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11090247992197,11095688334337)⟩,⟨powerIntervalFromScaled (95967806581858551/200000000000000000:ℚ) (3388098550759,3393664900176), powerIntervalFromScaled (13861174267590549/25000000000000000:ℚ) (4192438081253,4197969388033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16512326504860,16551621034726), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16815048773228,16856514976054)⟩,⟨powerIntervalFromScaled (301375615146951/25000000000000000:ℚ) (14851458190,14998876009), powerIntervalFromScaled (19248726252481449/200000000000000000:ℚ) (317364088783,319029241508)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12745253886857,12759914755717), powerIntervalFromScaled (3615774191/3212184000:ℚ) (12836773235878,12851975182126)⟩,⟨powerIntervalFromScaled (352067183077832853/1000000000000000000:ℚ) (2146624766644,2151640303436), powerIntervalFromScaled (16597925979262259/40000000000000000:ℚ) (2734942845570,2740326077199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11090247992197,11095688334337), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11336021794437,11342760957479)⟩,⟨powerIntervalFromScaled (502988605542532853/1000000000000000000:ℚ) (3631754725749,3637338235031), powerIntervalFromScaled (23217949557902259/40000000000000000:ℚ) (4485425231992,4490882953790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16815048773228,16856514976054), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17120665532572,17164350562571)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (79170354966667147/1000000000000000000:ℚ) (237987606907,239340748585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (3615774191/3212184000:ℚ) (12836773235878,12851975182126), powerIntervalFromScaled (151167271/133841000:ℚ) (12928637128118,12944385317016)⟩,⟨powerIntervalFromScaled (393182823056412367/1000000000000000000:ℚ) (2526150645425,2531427795484), powerIntervalFromScaled (458579334666162537/1000000000000000000:ℚ) (3169183664643,3174711965600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11336021794437,11342760957479), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11584631196958,11592709995574)⟩,⟨powerIntervalFromScaled (528350355200612367/1000000000000000000:ℚ) (3904859550251,3910432877889), powerIntervalFromScaled (608654478810262537/1000000000000000000:ℚ) (4810352462126,4815694695356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17120665532572,17164350562571), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59891726163087633/1000000000000000000:ℚ) (157732007356,158727827059)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12928637128118,12944385317016), powerIntervalFromScaled (365249513/321218400:ℚ) (13113399054308,13130255279222)⟩,⟨powerIntervalFromScaled (427465672902156577/1000000000000000000:ℚ) (2857412400116,2862846473640), powerIntervalFromScaled (112493416283922393/200000000000000000:ℚ) (4282128757849,4287640739154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11584631196958,11592709995574), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12090369609036,12101251489191)⟩,⟨powerIntervalFromScaled (530366051905256577/1000000000000000000:ℚ) (3926837071903,3932408292800), powerIntervalFromScaled (139373534907122393/200000000000000000:ℚ) (5872377661784,5877120849609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18054909847050,18105537230618)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22482568802962393/200000000000000000:ℚ) (398993359700,400947586114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13113399054308,13130255279222), powerIntervalFromScaled (919243939/803046000:ℚ) (13299540685691,13317525772113)⟩,⟨powerIntervalFromScaled (522068915790835721/1000000000000000000:ℚ) (3836626825846,3842205494121), powerIntervalFromScaled (333574302762360723/500000000000000000:ℚ) (5507008536733,5511993623193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12090369609036,12101251489191), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12607488553320,12621340845692)⟩,⟨powerIntervalFromScaled (591687408432935721/1000000000000000000:ℚ) (4614017232581,4619433377849), powerIntervalFromScaled (384725775025960723/500000000000000000:ℚ) (6795771331240,6799754026347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18054909847050,18105537230618), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18692261157974,18747757916712)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86498763125260723/500000000000000000:ℚ) (753219160186,756179236713)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13299540685691,13317525772113), powerIntervalFromScaled (616909397/535364000:ℚ) (13487063036468,13506197918826)⟩,⟨powerIntervalFromScaled (62673339414881747/100000000000000000:ℚ) (5022426196745,5027674954808), powerIntervalFromScaled (781858343665383617/1000000000000000000:ℚ) (6957895050541,6961723812282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12607488553320,12621340845692), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13136012906756,13153005605303)⟩,⟨powerIntervalFromScaled (66205262550111747/100000000000000000:ℚ) (5445119895345,5450142381845), powerIntervalFromScaled (851063556902483617/1000000000000000000:ℚ) (7884399585448,7887242593307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18692261157974,18747757916712), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19341254472295,19401816200984)⟩,⟨powerIntervalFromScaled (3717156593301747/100000000000000000:ℚ) (78088246528,78665084968), powerIntervalFromScaled (242586296437083617/1000000000000000000:ℚ) (1239748775332,1243680547687)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13487063036468,13506197918826), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (741550195499835139/1000000000000000000:ℚ) (6435700017749,6440003419307), powerIntervalFromScaled (453336848176712769/500000000000000000:ℚ) (8655369674747,8657265593596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13136012906756,13153005605303), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (741550195499835139/1000000000000000000:ℚ) (6435700017749,6440003419307), powerIntervalFromScaled (470889354662312769/500000000000000000:ℚ) (9153819830529,9155047426487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19341254472295,19401816200984), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (160627276385362769/500000000000000000:ℚ) (1875549695998,1880316825558)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T21Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T21Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T21Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T21Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T21Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T21Pack4Fast.wy smallRowParametersB1T21Pack4Fast.wz smallRowParametersB1T21Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9558357273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4576965273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-348931/1000000:ℚ)):ℝ)*|t|^p) :=
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB1T21Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h

#print axioms solution
