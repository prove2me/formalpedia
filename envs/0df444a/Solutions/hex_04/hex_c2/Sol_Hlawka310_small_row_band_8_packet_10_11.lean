-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_10_11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:47:35.615631+00:00
-- url     : https://prove2.me/submissions/ea0e0e83-e492-41d0-8c6a-3b44675455b1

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

def smallRowParametersB8T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5916139273129/8000000000000:ℚ),(5066323273129/8000000000000:ℚ),(397/12500:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (747574441/6424368000:ℚ) (89981791533,91938284391)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (371798021/2141456000:ℚ) (216132183551,219949744549)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (89981791533,91938284391), powerIntervalFromScaled (2978362567/12848736000:ℚ) (407011404420,413005092502)⟩,⟨powerIntervalFromScaled (242037519616160057/500000000000000000:ℚ) (3470381549445,3475659353362), powerIntervalFromScaled (715819929656697333/1000000000000000000:ℚ) (6140447431478,6144748956600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261), powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871)⟩,⟨powerIntervalFromScaled (219594656497710057/500000000000000000:ℚ) (3011137270128,3016331385368), powerIntervalFromScaled (689749806482997333/1000000000000000000:ℚ) (5816971052450,5821498338643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/2141456000:ℚ) (216132183551,219949744549), powerIntervalFromScaled (3714001811/12848736000:ℚ) (660009116918,668251769745)⟩,⟨powerIntervalFromScaled (229275185754010057/500000000000000000:ℚ) (3206712378039,3211953609373), powerIntervalFromScaled (703204890454897333/1000000000000000000:ℚ) (5983233569559,5987647953884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (407011404420,413005092502), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (311624565531108537/500000000000000000:ℚ) (5017296798941,5022268098594), powerIntervalFromScaled (839853983090402759/1000000000000000000:ℚ) (7752376936482,7755211439065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (280778495837358537/500000000000000000:ℚ) (4309599221931,4314811243375), powerIntervalFromScaled (795332558922302759/1000000000000000000:ℚ) (7160262228908,7163697479018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/12848736000:ℚ) (660009116918,668251769745), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (291952116676058537/500000000000000000:ℚ) (4562037833577,4567181822795), powerIntervalFromScaled (814554211840602759/1000000000000000000:ℚ) (7414085762079,7417271765383)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897)⟩,⟨powerIntervalFromScaled (92434005767299271/125000000000000000:ℚ) (6438639784663,6442711497035), powerIntervalFromScaled (422297590631815701/500000000000000000:ℚ) (7816299062812,7819064739971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257)⟩,⟨powerIntervalFromScaled (83779367325299271/125000000000000000:ℚ) (5578464929673,5583142215739), powerIntervalFromScaled (391599447453565701/500000000000000000:ℚ) (7001474759007,7005059398375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (698684981/1511616000:ℚ) (1845013046011,1859306733540)⟩,⟨powerIntervalFromScaled (86613186396761771/125000000000000000:ℚ) (5855833008153,5860334508424), powerIntervalFromScaled (402727081551815701/500000000000000000:ℚ) (7293572329030,7296878253680)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897), powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584)⟩,⟨powerIntervalFromScaled (155951330950247449/200000000000000000:ℚ) (6956632147737,6960258045126), powerIntervalFromScaled (52046468346392401/62500000000000000:ℚ) (7656821415134,7659757391311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377)⟩,⟨powerIntervalFromScaled (141398037954387449/200000000000000000:ℚ) (6030272806094,6034654036795), powerIntervalFromScaled (47734164099117401/62500000000000000:ℚ) (6749262582023,6753073836932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698684981/1511616000:ℚ) (1845013046011,1859306733540), powerIntervalFromScaled (25238503039/51394944000:ℚ) (2106704374658,2121740005684)⟩,⟨powerIntervalFromScaled (145902433248247449/200000000000000000:ℚ) (6312529615202,6316700991483), powerIntervalFromScaled (49147010488592401/62500000000000000:ℚ) (7042632375080,7046178784163)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1725122450205,1739020763859)⟩,⟨powerIntervalFromScaled (198883062889596751/250000000000000000:ℚ) (7162884863894,7166317603878), powerIntervalFromScaled (823179546338856399/1000000000000000000:ℚ) (7528884116825,7531953271739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2467876766320,2483694914331)⟩,⟨powerIntervalFromScaled (180266209127796751/250000000000000000:ℚ) (6206187917737,6210440528551), powerIntervalFromScaled (750621680902356399/1000000000000000000:ℚ) (6580741356192,6584696523475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25238503039/51394944000:ℚ) (2106704374658,2121740005684), powerIntervalFromScaled (51960219763/102789888000:ℚ) (2244647165020,2260012693030)⟩,⟨powerIntervalFromScaled (185858264660321751/250000000000000000:ℚ) (6489010941431,6493041851464), powerIntervalFromScaled (773091922215456399/1000000000000000000:ℚ) (6870067658755,6873772025647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1725122450205,1739020763859), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972)⟩,⟨powerIntervalFromScaled (398032421462545613/500000000000000000:ℚ) (7169881053980,7173307091168), powerIntervalFromScaled (25736214703888029/31250000000000000:ℚ) (7533945428664,7537009373809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2467876766320,2483694914331), powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624)⟩,⟨powerIntervalFromScaled (359969995929945613/500000000000000000:ℚ) (6192070400746,6196333600329), powerIntervalFromScaled (11707553733014327/15625000000000000:ℚ) (6563634062320,6567603495207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51960219763/102789888000:ℚ) (2244647165020,2260012693030), powerIntervalFromScaled (2226809727/4282912000:ℚ) (2387356461015,2403022458152)⟩,⟨powerIntervalFromScaled (371050402403545613/500000000000000000:ℚ) (6472055244472,6476099952047), powerIntervalFromScaled (12056349985045577/15625000000000000:ℚ) (6850819533981,6854541137066)⟩⟩])))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834)⟩,⟨powerIntervalFromScaled (159106649910118207/200000000000000000:ℚ) (7162897971642,7166330699077), powerIntervalFromScaled (205719203678130681/250000000000000000:ℚ) (7524845544861,7527918853305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2753522478359,2769785978301)⟩,⟨powerIntervalFromScaled (143559041880778207/200000000000000000:ℚ) (6165180050783,6169463291482), powerIntervalFromScaled (186731714457155681/250000000000000000:ℚ) (6533542989752,6537537359960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/4282912000:ℚ) (2387356461015,2403022458152), powerIntervalFromScaled (54926647133/102789888000:ℚ) (2534857823108,2550793363368)⟩,⟨powerIntervalFromScaled (147938894179438207/200000000000000000:ℚ) (6441465029440,6445534468194), powerIntervalFromScaled (192262182917380681/250000000000000000:ℚ) (6817719312731,6821470374650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476)⟩,⟨powerIntervalFromScaled (793939265452819711/1000000000000000000:ℚ) (7141972014141,7145424731484), powerIntervalFromScaled (821135362558657037/1000000000000000000:ℚ) (7501627053183,7504724180660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2753522478359,2769785978301), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929)⟩,⟨powerIntervalFromScaled (714632988007519711/1000000000000000000:ℚ) (6125600695696,6129913128149), powerIntervalFromScaled (743554695632357037/1000000000000000000:ℚ) (6490559719637,6494589366196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54926647133/102789888000:ℚ) (2534857823108,2550793363368), powerIntervalFromScaled (28204930409/51394944000:ℚ) (2687176243347,2703348929360)⟩,⟨powerIntervalFromScaled (736216083564419711/1000000000000000000:ℚ) (6397327116899,6401431872104), powerIntervalFromScaled (765421161157457037/1000000000000000000:ℚ) (6770859425375,6774651797584)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493)⟩,⟨powerIntervalFromScaled (791284900330133409/1000000000000000000:ℚ) (7107168042843,7110653812400), powerIntervalFromScaled (818336740066351489/1000000000000000000:ℚ) (7464360791617,7467495933597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3056243112111,3072830733716)⟩,⟨powerIntervalFromScaled (710456016107833409/1000000000000000000:ℚ) (6073443456950,6077793797197), powerIntervalFromScaled (739169923326751489/1000000000000000000:ℚ) (6434802837577,6438877634887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28204930409/51394944000:ℚ) (2687176243347,2703348929360), powerIntervalFromScaled (19297691501/34263296000:ℚ) (2844336172858,2860712161522)⟩,⟨powerIntervalFromScaled (731667873327233409/1000000000000000000:ℚ) (6339758217755,6343908379007), powerIntervalFromScaled (760726157539851489/1000000000000000000:ℚ) (6710361874665,6714206891164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511)⟩,⟨powerIntervalFromScaled (787572388504176779/1000000000000000000:ℚ) (7058579464790,7062110968158), powerIntervalFromScaled (814483426236216351/1000000000000000000:ℚ) (7413145942418,7416332891856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3056243112111,3072830733716), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505)⟩,⟨powerIntervalFromScaled (705267182404776779/1000000000000000000:ℚ) (6008846939260,6013243336621), powerIntervalFromScaled (733775737595416351/1000000000000000000:ℚ) (6366418128875,6370547355614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19297691501/34263296000:ℚ) (2844336172858,2860712161522), powerIntervalFromScaled (14844072047/25697472000:ℚ) (3006361547328,3022905574359)⟩,⟨powerIntervalFromScaled (726052284419376779/1000000000000000000:ℚ) (6268905191762,6273110206214), powerIntervalFromScaled (754966431520716351/1000000000000000000:ℚ) (6636378492891,6640286824583)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602)⟩,⟨powerIntervalFromScaled (383766602039370491/500000000000000000:ℚ) (6798129814049,6801898201880), powerIntervalFromScaled (818389588238827123/1000000000000000000:ℚ) (7465063973391,7468198400537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3542677600221,3559503938347)⟩,⟨powerIntervalFromScaled (341208357002120491/500000000000000000:ℚ) (5726979701414,5731565264728), powerIntervalFromScaled (736186997795927123/1000000000000000000:ℚ) (6396958444613,6401063492971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14844072047/25697472000:ℚ) (3006361547328,3022905574359), powerIntervalFromScaled (10390452593/17131648000:ℚ) (3345101937081,3361870680064)⟩,⟨powerIntervalFromScaled (351090019916270491/500000000000000000:ℚ) (5970517876451,5974941131960), powerIntervalFromScaled (756956370589327123/1000000000000000000:ℚ) (6661909988447,6665796603263)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054)⟩,⟨powerIntervalFromScaled (47117312670157877/62500000000000000:ℚ) (6622413870885,6626334021184), powerIntervalFromScaled (804314111038385881/1000000000000000000:ℚ) (7278518266043,7281838971058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3542677600221,3559503938347), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702)⟩,⟨powerIntervalFromScaled (41633854872357877/62500000000000000:ℚ) (5528837904882,5533544583188), powerIntervalFromScaled (719262278315985881/1000000000000000000:ℚ) (6183569546197,6187839099531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10390452593/17131648000:ℚ) (3345101937081,3361870680064), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641)⟩,⟨powerIntervalFromScaled (42791008153989127/62500000000000000:ℚ) (5754414895749,5758982905979), powerIntervalFromScaled (739019844629985881/1000000000000000000:ℚ) (6432897111801,6436973440111)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385)⟩,⟨powerIntervalFromScaled (622427225509031759/1000000000000000000:ℚ) (5007648089188,5012623683719), powerIntervalFromScaled (814654985845874121/1000000000000000000:ℚ) (7415423802031,7418608458011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5450342059266,5465467342086)⟩,⟨powerIntervalFromScaled (526227259238931759/1000000000000000000:ℚ) (3919865849715,3925140730222), powerIntervalFromScaled (726945529012974121/1000000000000000000:ℚ) (6280158684374,6284355062985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641), powerIntervalFromScaled (9646856551/12848736000:ℚ) (5338271505170,5353593649769)⟩,⟨powerIntervalFromScaled (537414628470631759/1000000000000000000:ℚ) (4042017950008,4047278867240), powerIntervalFromScaled (745462822053574121/1000000000000000000:ℚ) (6514870697402,6518880441952)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (339494097531562769/500000000000000000:ℚ) (5685056737297,5689668758394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5450342059266,5465467342086), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (12010891549014927/31250000000000000:ℚ) (2478747032766,2483716591511), powerIntervalFromScaled (291327897036812769/500000000000000000:ℚ) (4547816438483,4552964804058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/12848736000:ℚ) (5338271505170,5353593649769), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (12010891549014927/31250000000000000:ℚ) (2478747032766,2483716591511), powerIntervalFromScaled (296931424741612769/500000000000000000:ℚ) (4675978102532,4681084747982)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (808461307109/1250000000000:ℚ) (5295865478792,5300701496757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7335091051773/10000000000000:ℚ) (6363043863854,6367175749080)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130)⟩,⟨powerIntervalFromScaled (76729793086858537/500000000000000000:ℚ) (649526366766,652081374648), powerIntervalFromScaled (669624516245402759/1000000000000000000:ℚ) (5571055275181,5575736990083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556)⟩,⟨powerIntervalFromScaled (118679242865258537/500000000000000000:ℚ) (1227137381373,1230839592955), powerIntervalFromScaled (739613307788002759/1000000000000000000:ℚ) (6440434048461,6444504317103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (1090949333/755808000:ℚ) (22257529139855,22339367959429)⟩,⟨powerIntervalFromScaled (161733600507058537/500000000000000000:ℚ) (1927443879048,1932005894811), powerIntervalFromScaled (859111919475302759/1000000000000000000:ℚ) (8013040426575,8015589591698)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203)⟩,⟨powerIntervalFromScaled (411847821847574001/1000000000000000000:ℚ) (2741640599791,2746739619702), powerIntervalFromScaled (704949410430297333/1000000000000000000:ℚ) (6004898015054,6009297195775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621)⟩,⟨powerIntervalFromScaled (481284534853774001/1000000000000000000:ℚ) (3441237983796,3446513200883), powerIntervalFromScaled (766062666972097333/1000000000000000000:ℚ) (6779138809235,6782923916333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090949333/755808000:ℚ) (22257529139855,22339367959429), powerIntervalFromScaled (38575491007/25697472000:ℚ) (24243644849517,24342328779371)⟩,⟨powerIntervalFromScaled (599816455176474001/1000000000000000000:ℚ) (4744516297739,4749598553878), powerIntervalFromScaled (903670986747097333/1000000000000000000:ℚ) (8626439791539,8628270180391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219)⟩,⟨powerIntervalFromScaled (248655017174460057/500000000000000000:ℚ) (3609652524658,3614937887972), powerIntervalFromScaled (202952380062655251/250000000000000000:ℚ) (7377671977612,7380894514163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136)⟩,⟨powerIntervalFromScaled (278958714476760057/500000000000000000:ℚ) (4268915932832,4274136963833), powerIntervalFromScaled (215736982235580251/250000000000000000:ℚ) (8065285105329,8067775604352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38575491007/25697472000:ℚ) (24243644849517,24342328779371), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848)⟩,⟨powerIntervalFromScaled (347180016717110057/500000000000000000:ℚ) (5873772932989,5878262404648), powerIntervalFromScaled (254958580153380251/250000000000000000:ℚ) (10290214515011,10290637844277)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25287963198788,25395810600194)⟩,⟨powerIntervalFromScaled (319968507461217077/500000000000000000:ℚ) (5214460182232,5219337958707), powerIntervalFromScaled (811306869180901391/1000000000000000000:ℚ) (7371009423444,7374238616544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717)⟩,⟨powerIntervalFromScaled (345316488104267077/500000000000000000:ℚ) (5827839001856,5832359114301), powerIntervalFromScaled (857041633233201391/1000000000000000000:ℚ) (7984888481685,7987469056561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848), powerIntervalFromScaled (81600623069/51394944000:ℚ) (27395883412231,27522826987744)⟩,⟨powerIntervalFromScaled (423066350741267077/500000000000000000:ℚ) (7837063743798,7839806901823), powerIntervalFromScaled (1024008507935901391/1000000000000000000:ℚ) (10351621624671,10352136049329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25287963198788,25395810600194), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347)⟩,⟨powerIntervalFromScaled (42747819835323183/62500000000000000:ℚ) (5745944864495,5750518313936), powerIntervalFromScaled (861193097289635531/1000000000000000000:ℚ) (8041371858874,8043889270765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165)⟩,⟨powerIntervalFromScaled (45580991308173183/62500000000000000:ℚ) (6309799511396,6313973005541), powerIntervalFromScaled (901244679871435531/1000000000000000000:ℚ) (8592674542646,8594546166490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81600623069/51394944000:ℚ) (27395883412231,27522826987744), powerIntervalFromScaled (41541918377/25697472000:ℚ) (28493093255167,28630277730852)⟩,⟨powerIntervalFromScaled (55922321169341933/62500000000000000:ℚ) (8502596726850,8504577423037), powerIntervalFromScaled (1078588053940135531/1000000000000000000:ℚ) (11164985558202,11166754922000)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354)⟩,⟨powerIntervalFromScaled (18189432277791059/25000000000000000:ℚ) (6288121735167,6292311985514), powerIntervalFromScaled (455351266291939859/500000000000000000:ℚ) (8724527815732,8726237344535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776)⟩,⟨powerIntervalFromScaled (19181697510213559/25000000000000000:ℚ) (6794702359287,6798473770210), powerIntervalFromScaled (472394946563039859/500000000000000000:ℚ) (9204943520591,9206038583216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41541918377/25697472000:ℚ) (28493093255167,28630277730852), powerIntervalFromScaled (28189016813/17131648000:ℚ) (29613661910471,29761507234985)⟩,⟨powerIntervalFromScaled (23574524731648559/25000000000000000:ℚ) (9179246594146,9180375451257), powerIntervalFromScaled (566403521773489859/500000000000000000:ℚ) (11991808395180,11994940978160)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27959234316206,28091411062624)⟩,⟨powerIntervalFromScaled (803229624042190071/1000000000000000000:ℚ) (7264207004997,7267541719668), powerIntervalFromScaled (452067272942617129/500000000000000000:ℚ) (8632895562566,8634718045858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030)⟩,⟨powerIntervalFromScaled (837003781970590071/1000000000000000000:ℚ) (7714029278334,7716904707703), powerIntervalFromScaled (467566971662917129/500000000000000000:ℚ) (9068035021976,9069308942355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28189016813/17131648000:ℚ) (29613661910471,29761507234985), powerIntervalFromScaled (170617314563/102789888000:ℚ) (30182729122230,30336064092368)⟩,⟨powerIntervalFromScaled (1023260111951290071/1000000000000000000:ℚ) (10340603432092,10341101472920), powerIntervalFromScaled (564299924429817129/500000000000000000:ℚ) (11926989852927,11930012524238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27959234316206,28091411062624), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586)⟩,⟨powerIntervalFromScaled (825350450722893181/1000000000000000000:ℚ) (7557864882127,7560904140281), powerIntervalFromScaled (927950667118962883/1000000000000000000:ℚ) (8966605198515,8968009718082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746)⟩,⟨powerIntervalFromScaled (856062333970993181/1000000000000000000:ℚ) (7971582738625,7974178109502), powerIntervalFromScaled (955791290634962883/1000000000000000000:ℚ) (9361712553873,9362599229086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170617314563/102789888000:ℚ) (30182729122230,30336064092368), powerIntervalFromScaled (21512566031/12848736000:ℚ) (30757663898147,30916595581359)⟩,⟨powerIntervalFromScaled (1047699931325293181/1000000000000000000:ℚ) (10702309744567,10703354364020), powerIntervalFromScaled (1154780733596262883/1000000000000000000:ℚ) (12332130942691,12335848823075)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586), powerIntervalFromScaled (167698627981/102789888000:ℚ) (29068490122612,29211123803504)⟩,⟨powerIntervalFromScaled (847362940274028271/1000000000000000000:ℚ) (7853690966246,7856416035275), powerIntervalFromScaled (237916040428282311/250000000000000000:ℚ) (9302803746163,9303769171670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068)⟩,⟨powerIntervalFromScaled (874942956823128271/1000000000000000000:ℚ) (8229338773238,8231641913897), powerIntervalFromScaled (244068755142382311/250000000000000000:ℚ) (9655811358046,9656296991293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21512566031/12848736000:ℚ) (30757663898147,30916595581359), powerIntervalFromScaled (3403602783/2015488000:ℚ) (31338475387204,31503111535863)⟩,⟨powerIntervalFromScaled (1072035109259328271/1000000000000000000:ℚ) (11066316237652,11067928687706), powerIntervalFromScaled (295215733737257311/250000000000000000:ℚ) (12739937437787,12744374465374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (29068490122612,29211123803504), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783)⟩,⟨powerIntervalFromScaled (869265827844356541/1000000000000000000:ℚ) (8151564308821,8153956862779), powerIntervalFromScaled (487636821588720263/500000000000000000:ℚ) (9641367513596,9641873146077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187)⟩,⟨powerIntervalFromScaled (893644218199556541/1000000000000000000:ℚ) (8487174139443,8489173373521), powerIntervalFromScaled (498291784208920263/500000000000000000:ℚ) (9950203054544,9950274380658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3403602783/2015488000:ℚ) (31338475387204,31503111535863), powerIntervalFromScaled (87533477809/51394944000:ℚ) (31925172673955,32095621721371)⟩,⟨powerIntervalFromScaled (1096264354303556541/1000000000000000000:ℚ) (11432506426334,11434707515622), powerIntervalFromScaled (603422519318120263/500000000000000000:ℚ) (13150289191548,13155468838007)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30201143335694,30354656778129)⟩,⟨powerIntervalFromScaled (891057873236498077/1000000000000000000:ℚ) (8451367215837,8453409334587), powerIntervalFromScaled (998777752190653797/1000000000000000000:ℚ) (9982175879754,9982201450891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173)⟩,⟨powerIntervalFromScaled (912164712019398077/1000000000000000000:ℚ) (8744968552080,8746652694920), powerIntervalFromScaled (1016715398295053797/1000000000000000000:ℚ) (10244406400301,10244762118259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87533477809/51394944000:ℚ) (31925172673955,32095621721371), powerIntervalFromScaled (176550169303/102789888000:ℚ) (32517764779523,32694135836020)⟩,⟨powerIntervalFromScaled (1120386400083598077/1000000000000000000:ℚ) (11800766466143,11803576561288), powerIntervalFromScaled (1232725657979753797/1000000000000000000:ℚ) (13563068605901,13569013877487)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30201143335694,30354656778129), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688)⟩,⟨powerIntervalFromScaled (91273786003522663/100000000000000000:ℚ) (8752985055479,8754659223667), powerIntervalFromScaled (511087577815608497/500000000000000000:ℚ) (10324636793507,10325111122274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793)⟩,⟨powerIntervalFromScaled (93050305754582663/100000000000000000:ℚ) (9002604547900,9003962902764), powerIntervalFromScaled (518334501070858497/500000000000000000:ℚ) (10538570779464,10539365753705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176550169303/102789888000:ℚ) (32517764779523,32694135836020), powerIntervalFromScaled (14836115249/8565824000:ℚ) (33116260662572,33298663511615)⟩,⟨powerIntervalFromScaled (114440000441812663/100000000000000000:ℚ) (12170985019876,12174424046927), powerIntervalFromScaled (629251716461958497/500000000000000000:ℚ) (13978160507727,13984893946432)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688), powerIntervalFromScaled (345779751757/205579776000:ℚ) (31066032328790,31227986400007)⟩,⟨powerIntervalFromScaled (238091263172374851/250000000000000000:ℚ) (9312799707885,9313751808211), powerIntervalFromScaled (508027118821048209/500000000000000000:ℚ) (10234704060637,10235045496064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116)⟩,⟨powerIntervalFromScaled (241679589109549851/250000000000000000:ℚ) (9518243918434,9518918765975), powerIntervalFromScaled (514399654976498209/500000000000000000:ℚ) (10422240836546,10422860670802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14836115249/8565824000:ℚ) (33116260662572,33298663511615), powerIntervalFromScaled (357549979661/205579776000:ℚ) (33417725303391,33603185426818)⟩,⟨powerIntervalFromScaled (296591101597749851/250000000000000000:ℚ) (12826484941357,12831077030902), powerIntervalFromScaled (626787070161598209/500000000000000000:ℚ) (13898482591082,13905063345391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (31066032328790,31227986400007), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145)⟩,⟨powerIntervalFromScaled (481640557551056227/500000000000000000:ℚ) (9468917114356,9469659115133), powerIntervalFromScaled (128438520238554003/125000000000000000:ℚ) (10403193749546,10403785085151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116), powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306)⟩,⟨powerIntervalFromScaled (487951038413006227/500000000000000000:ℚ) (9650431231488,9650924317788), powerIntervalFromScaled (129810814378066503/125000000000000000:ℚ) (10565494769385,10566330543197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357549979661/205579776000:ℚ) (33417725303391,33603185426818), powerIntervalFromScaled (179516596673/102789888000:ℚ) (33720669220260,33909214314639)⟩,⟨powerIntervalFromScaled (599225206281106227/500000000000000000:ℚ) (13017261946295,13022198802614), powerIntervalFromScaled (158277580669729003/125000000000000000:ℚ) (14103189163468,14110163508422)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31649975038395,31817691197386)⟩,⟨powerIntervalFromScaled (974168685072686627/1000000000000000000:ℚ) (9625437516501,9625965169991), powerIntervalFromScaled (1038934481984548127/1000000000000000000:ℚ) (10572134100005,10572979949998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414)⟩,⟨powerIntervalFromScaled (985039681282386627/1000000000000000000:ℚ) (9782522330541,9782831194313), powerIntervalFromScaled (1048128149487348127/1000000000000000000:ℚ) (10708681994091,10709736402312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179516596673/102789888000:ℚ) (33720669220260,33909214314639), powerIntervalFromScaled (120172135677/68526592000:ℚ) (34025093515867,34216751360843)⟩,⟨powerIntervalFromScaled (1210508814901986627/1000000000000000000:ℚ) (13208480758601,13213767222075), powerIntervalFromScaled (1278840498330248127/1000000000000000000:ℚ) (14308397089816,14315770286139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31649975038395,31817691197386), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809)⟩,⟨powerIntervalFromScaled (246256904453654879/250000000000000000:ℚ) (9782347571884,9782656681083), powerIntervalFromScaled (1050333041535063867/1000000000000000000:ℚ) (10741511473189,10742616399077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241)⟩,⟨powerIntervalFromScaled (248532751272504879/250000000000000000:ℚ) (9914503420426,9914625660708), powerIntervalFromScaled (1057724035678263867/1000000000000000000:ℚ) (10851788253477,10853063927582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120172135677/68526592000:ℚ) (34025093515867,34216751360843), powerIntervalFromScaled (90499905179/51394944000:ℚ) (34330999289171,34525797747233)⟩,⟨powerIntervalFromScaled (305634866390454879/250000000000000000:ℚ) (13400128258933,13405769114888), powerIntervalFromScaled (1291433539677463867/1000000000000000000:ℚ) (14514092862430,14521870113865)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32239808354455,32413395395315)⟩,⟨powerIntervalFromScaled (995857769860763511/1000000000000000000:ℚ) (9939634091272,9939720509816), powerIntervalFromScaled (1061703685645271391/1000000000000000000:ℚ) (10911312379919,10912680890589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364)⟩,⟨powerIntervalFromScaled (1003175884941163511/1000000000000000000:ℚ) (10046294130867,10046360854975), powerIntervalFromScaled (1067273997450171391/1000000000000000000:ℚ) (10994799437245,10996298945575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90499905179/51394944000:ℚ) (34330999289171,34525797747233), powerIntervalFromScaled (363482834401/205579776000:ℚ) (34638387635427,34836354651682)⟩,⟨powerIntervalFromScaled (1234542218035863511/1000000000000000000:ℚ) (13592191457868,13598191436689), powerIntervalFromScaled (1303999611281971391/1000000000000000000:ℚ) (14720263101709,14728449555110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32239808354455,32413395395315), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663)⟩,⟨powerIntervalFromScaled (503329499520200849/500000000000000000:ℚ) (10097143666787,10097284034725), powerIntervalFromScaled (1073046260796769141/1000000000000000000:ℚ) (11081523476931,11083160028734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158)⟩,⟨powerIntervalFromScaled (506087079457050849/500000000000000000:ℚ) (10177823164526,10178081134106), powerIntervalFromScaled (1076777860146269141/1000000000000000000:ℚ) (11137701579178,11139427427187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363482834401/205579776000:ℚ) (34638387635427,34836354651682), powerIntervalFromScaled (60827674681/34263296000:ℚ) (34947259646219,35148423248158)⟩,⟨powerIntervalFromScaled (623258463568800849/500000000000000000:ℚ) (13784657493024,13791021270256), powerIntervalFromScaled (1316538556446269141/1000000000000000000:ℚ) (14926894553353,14935495298776)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32835541264734,33015108656501)⟩,⟨powerIntervalFromScaled (203486232891637951/200000000000000000:ℚ) (10254913308061,10255284507855), powerIntervalFromScaled (1084360614845188829/1000000000000000000:ℚ) (11252131563326,11254040560165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822)⟩,⟨powerIntervalFromScaled (204225133290257951/200000000000000000:ℚ) (10309199464473,10309650901065), powerIntervalFromScaled (1086235450577288829/1000000000000000000:ℚ) (11280480854474,11282435484974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60827674681/34263296000:ℚ) (34947259646219,35148423248158), powerIntervalFromScaled (366449261771/205579776000:ℚ) (35257616409483,35462004706755)⟩,⟨powerIntervalFromScaled (251692689795757951/200000000000000000:ℚ) (13977513626304,13984245822770), powerIntervalFromScaled (1329050219870588829/1000000000000000000:ℚ) (15133974085705,15142994156503)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32835541264734,33015108656501), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (514087063236587231/500000000000000000:ℚ) (10413016731566,10413622758258), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515015124168787231/500000000000000000:ℚ) (10440409873869,10441056939738), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366449261771/205579776000:ℚ) (35257616409483,35462004706755), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35569459009537,35777100193725)⟩,⟨powerIntervalFromScaled (635190820474037231/500000000000000000:ℚ) (14170747241232,14177852423139), powerIntervalFromScaled (1341534447629707491/1000000000000000000:ℚ) (15341488687169,15350933060089)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (3518156803/12848736000:ℚ) (586173230965,593815368803)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807), powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315)⟩,⟨powerIntervalFromScaled (188067736675510057/500000000000000000:ℚ) (2401862259462,2406786564629), powerIntervalFromScaled (644172470841397333/1000000000000000000:ℚ) (5264879956737,5269732082558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261), powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871)⟩,⟨powerIntervalFromScaled (219594656497710057/500000000000000000:ℚ) (3011137270128,3016331385368), powerIntervalFromScaled (689749806482997333/1000000000000000000:ℚ) (5816971052450,5821498338643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/12848736000:ℚ) (586173230965,593815368803), powerIntervalFromScaled (1963766233/5139494400:ℚ) (1216048694956,1227804645080)⟩,⟨powerIntervalFromScaled (201297541987260057/500000000000000000:ℚ) (2652256185411,2657315435240), powerIntervalFromScaled (666200785713497333/1000000000000000000:ℚ) (5529553539244,5534259798235)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366)⟩,⟨powerIntervalFromScaled (265742306297408537/500000000000000000:ℚ) (3977122757896,3982391763620), powerIntervalFromScaled (65988785890133311/100000000000000000:ℚ) (5453285994987,5458036190525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1194450258069,1206096099748)⟩,⟨powerIntervalFromScaled (301155264778308537/500000000000000000:ℚ) (4773321257105,4778392837652), powerIntervalFromScaled (72260881264323311/100000000000000000:ℚ) (6225582255965,6229820245047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/5139494400:ℚ) (1216048694956,1227804645080), powerIntervalFromScaled (22420179889/51394944000:ℚ) (1625488657937,1639029448178)⟩,⟨powerIntervalFromScaled (279508597356808537/500000000000000000:ℚ) (4281196395494,4286414765321), powerIntervalFromScaled (68622650775773311/100000000000000000:ℚ) (5773678237051,5778233810346)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (566618410411195661/1000000000000000000:ℚ) (4366377387190,4371575914224), powerIntervalFromScaled (690565858171802759/1000000000000000000:ℚ) (5827012848970,5831533507766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1194450258069,1206096099748), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (644622573035795661/1000000000000000000:ℚ) (5270247031615,5275096386054), powerIntervalFromScaled (761110097725502759/1000000000000000000:ℚ) (6715302729040,6719143475312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22420179889/51394944000:ℚ) (1625488657937,1639029448178), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (594467370641395661/1000000000000000000:ℚ) (4682923063498,4688027302889), powerIntervalFromScaled (718006257738702759/1000000000000000000:ℚ) (6167824450183,6172105727486)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404)⟩,⟨powerIntervalFromScaled (76664758710961771/125000000000000000:ℚ) (4901103873356,4906125107641), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (927505853/2015488000:ℚ) (1827388166692,1841626026275)⟩,⟨powerIntervalFromScaled (86834195237574271/125000000000000000:ℚ) (5877642167152,5882129034197), powerIntervalFromScaled (188277559966489257/250000000000000000:ℚ) (6612590824955,6616519263436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (10637582491/20557977600:ℚ) (2362430221698,2378046619023)⟩,⟨powerIntervalFromScaled (80128937828224271/125000000000000000:ℚ) (5227474575106,5232345797336), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444)⟩,⟨powerIntervalFromScaled (309177277625999461/500000000000000000:ℚ) (4959923513857,4964919958375), powerIntervalFromScaled (339654802658565701/500000000000000000:ℚ) (5688982735342,5693592297499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1827388166692,1841626026275), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257)⟩,⟨powerIntervalFromScaled (351447863835349461/500000000000000000:ℚ) (5979396778829,5983813844005), powerIntervalFromScaled (380239332862665701/500000000000000000:ℚ) (6707177555077,6711025320920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10637582491/20557977600:ℚ) (2362430221698,2378046619023), powerIntervalFromScaled (27985215007/51394944000:ℚ) (2641545337744,2657651228129)⟩,⟨powerIntervalFromScaled (322865915391749461/500000000000000000:ℚ) (5283481298201,5288323785395), powerIntervalFromScaled (353487230112365701/500000000000000000:ℚ) (6030077098263,6034458467994)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819)⟩,⟨powerIntervalFromScaled (123886770205547449/200000000000000000:ℚ) (4972556973271,4977547962348), powerIntervalFromScaled (42459781463792401/62500000000000000:ℚ) (5689555662810,5694164865805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377)⟩,⟨powerIntervalFromScaled (141398037954387449/200000000000000000:ℚ) (6030272806094,6034654036795), powerIntervalFromScaled (47734164099117401/62500000000000000:ℚ) (6749262582023,6753073836932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27985215007/51394944000:ℚ) (2641545337744,2657651228129), powerIntervalFromScaled (58752947573/102789888000:ℚ) (2937673963515,2954151756262)⟩,⟨powerIntervalFromScaled (129254198236687449/200000000000000000:ℚ) (5289917649522,5294756779697), powerIntervalFromScaled (44168683665261151/62500000000000000:ℚ) (6026649368595,6031033171893)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897)⟩,⟨powerIntervalFromScaled (158016571963646751/250000000000000000:ℚ) (5121171701181,5126095087347), powerIntervalFromScaled (663179672036156399/1000000000000000000:ℚ) (5493013391035,5497740889902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2467876766320,2483694914331)⟩,⟨powerIntervalFromScaled (180266209127796751/250000000000000000:ℚ) (6206187917737,6210440528551), powerIntervalFromScaled (750621680902356399/1000000000000000000:ℚ) (6580741356192,6584696523475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58752947573/102789888000:ℚ) (2937673963515,2954151756262), powerIntervalFromScaled (24057682541/41115955200:ℚ) (3092167834356,3108784544487)⟩,⟨powerIntervalFromScaled (164638968373896751/250000000000000000:ℚ) (5437236659741,5441995906810), powerIntervalFromScaled (689994963329756399/1000000000000000000:ℚ) (5819987219342,5824512517534)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930)⟩,⟨powerIntervalFromScaled (314771770714645613/500000000000000000:ℚ) (5091382908571,5096320347133), powerIntervalFromScaled (10318444383845577/15625000000000000:ℚ) (5459224967882,5463971796753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2467876766320,2483694914331), powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624)⟩,⟨powerIntervalFromScaled (359969995929945613/500000000000000000:ℚ) (6192070400746,6196333600329), powerIntervalFromScaled (11707553733014327/15625000000000000:ℚ) (6563634062320,6567603495207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24057682541/41115955200:ℚ) (3092167834356,3108784544487), powerIntervalFromScaled (15383866283/25697472000:ℚ) (3250973711558,3267696453104)⟩,⟨powerIntervalFromScaled (327816702655945613/500000000000000000:ℚ) (5402075481980,5406854321401), powerIntervalFromScaled (10732098939208077/15625000000000000:ℚ) (5781385230277,5785935801880)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332)⟩,⟨powerIntervalFromScaled (125209137720158207/200000000000000000:ℚ) (5050170519324,5055126986441), powerIntervalFromScaled (164151735227405681/250000000000000000:ℚ) (5413780440521,5418552794122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2753522478359,2769785978301)⟩,⟨powerIntervalFromScaled (143559041880778207/200000000000000000:ℚ) (6165180050783,6169463291482), powerIntervalFromScaled (186731714457155681/250000000000000000:ℚ) (6533542989752,6537537359960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/25697472000:ℚ) (3250973711558,3267696453104), powerIntervalFromScaled (125853447823/205579776000:ℚ) (3414110372994,3430905133999)⟩,⟨powerIntervalFromScaled (130336658766818207/200000000000000000:ℚ) (5354664565276,5359469302387), powerIntervalFromScaled (170671751653805681/250000000000000000:ℚ) (5730288880243,5734872336322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141)⟩,⟨powerIntervalFromScaled (621575735686319711/1000000000000000000:ℚ) (4997658238733,5002638251876), powerIntervalFromScaled (651862485074157037/1000000000000000000:ℚ) (5356812447535,5361616024377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2753522478359,2769785978301), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929)⟩,⟨powerIntervalFromScaled (714632988007519711/1000000000000000000:ℚ) (6125600695696,6129913128149), powerIntervalFromScaled (743554695632357037/1000000000000000000:ℚ) (6490559719637,6494589366196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125853447823/205579776000:ℚ) (3414110372994,3430905133999), powerIntervalFromScaled (64317982691/102789888000:ℚ) (3581596255688,3598427914728)⟩,⟨powerIntervalFromScaled (646708185027619711/1000000000000000000:ℚ) (5295138560452,5299974959292), powerIntervalFromScaled (677495906168857037/1000000000000000000:ℚ) (5666839729286,5671463109144)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141), powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902)⟩,⟨powerIntervalFromScaled (599128687189233409/1000000000000000000:ℚ) (4736582668562,4741667821007), powerIntervalFromScaled (656106848452916351/1000000000000000000:ℚ) (5407766761870,5412542452244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505)⟩,⟨powerIntervalFromScaled (694663430028933409/1000000000000000000:ℚ) (5877517117863,5882004069144), powerIntervalFromScaled (749126190258716351/1000000000000000000:ℚ) (6561624808122,6565595912311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64317982691/102789888000:ℚ) (3581596255688,3598427914728), powerIntervalFromScaled (15788353/24185856:ℚ) (3929687809036,3946483541108)⟩,⟨powerIntervalFromScaled (623090735368633409/1000000000000000000:ℚ) (5015436868124,5020408997751), powerIntervalFromScaled (681240423237716351/1000000000000000000:ℚ) (5712585435597,5717180133008)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079)⟩,⟨powerIntervalFromScaled (292295783565520491/500000000000000000:ℚ) (4569873443095,4575014993853), powerIntervalFromScaled (640650953093927123/1000000000000000000:ℚ) (5222948359565,5227821866546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3542677600221,3559503938347)⟩,⟨powerIntervalFromScaled (341208357002120491/500000000000000000:ℚ) (5726979701414,5731565264728), powerIntervalFromScaled (736186997795927123/1000000000000000000:ℚ) (6396958444613,6401063492971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/24185856:ℚ) (3929687809036,3946483541108), powerIntervalFromScaled (69883017809/102789888000:ℚ) (4295389544873,4311995938681)⟩,⟨powerIntervalFromScaled (303583756985420491/500000000000000000:ℚ) (4829573374972,4834623389540), powerIntervalFromScaled (664623744418527123/1000000000000000000:ℚ) (5510469835838,5515187231084)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (621396254123785881/1000000000000000000:ℚ) (4995553325470,5000534265984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3542677600221,3559503938347), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702)⟩,⟨powerIntervalFromScaled (41633854872357877/62500000000000000:ℚ) (5528837904882,5533544583188), powerIntervalFromScaled (719262278315985881/1000000000000000000:ℚ) (6183569546197,6187839099531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/102789888000:ℚ) (4295389544873,4311995938681), powerIntervalFromScaled (9083191921/12848736000:ℚ) (4678837969116,4695093276535)⟩,⟨powerIntervalFromScaled (36699271223401627/62500000000000000:ℚ) (4599514796768,4604646948874), powerIntervalFromScaled (643991083850785881/1000000000000000000:ℚ) (5262717561760,5267570801952)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6516230664244,6528986649039)⟩,⟨powerIntervalFromScaled (419875328543631759/1000000000000000000:ℚ) (2819939470360,2825069883171), powerIntervalFromScaled (626940036894674121/1000000000000000000:ℚ) (5060697881406,5065649533584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5450342059266,5465467342086)⟩,⟨powerIntervalFromScaled (526227259238931759/1000000000000000000:ℚ) (3919865849715,3925140730222), powerIntervalFromScaled (726945529012974121/1000000000000000000:ℚ) (6280158684374,6284355062985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/12848736000:ℚ) (4678837969116,4695093276535), powerIntervalFromScaled (20948901401/25697472000:ℚ) (6392682924488,6405756936798)⟩,⟨powerIntervalFromScaled (432198299767731759/1000000000000000000:ℚ) (2941475185286,2946648170602), powerIntervalFromScaled (647936970023774121/1000000000000000000:ℚ) (5309821217486,5314649895471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6516230664244,6528986649039), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (238033466787912769/500000000000000000:ℚ) (3386954090776,3392223542262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5450342059266,5465467342086), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (12010891549014927/31250000000000000:ℚ) (2478747032766,2483716591511), powerIntervalFromScaled (291327897036812769/500000000000000000:ℚ) (4547816438483,4552964804058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/25697472000:ℚ) (6392682924488,6405756936798), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (244210853775712769/500000000000000000:ℚ) (3515931060971,3521212205113)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (927505853/856582400:ℚ) (11893606790286,11903071750478)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13307477845322,13324931907384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (679349143515385881/1000000000000000000:ℚ) (5689465749831,5694075009197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11893606790286,11903071750478), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (592609084025285881/1000000000000000000:ℚ) (4661584721842,4666696306663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13307477845322,13324931907384), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (768343152331485881/1000000000000000000:ℚ) (6808596887236,6812356027536)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405)⟩,⟨powerIntervalFromScaled (406532782375195661/1000000000000000000:ℚ) (2690181704352,2695258348728), powerIntervalFromScaled (645088483472902759/1000000000000000000:ℚ) (5275804416905,5280650893425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (927505853/685265920:ℚ) (19345386225788,19404031902045)⟩,⟨powerIntervalFromScaled (320424067091595661/1000000000000000000:ℚ) (1901049985274,1905587258197), powerIntervalFromScaled (565578313736902759/1000000000000000000:ℚ) (4354690684958,4359892076643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (72505495951/51394944000:ℚ) (21173963308937,21246953209569)⟩,⟨powerIntervalFromScaled (494859999266395661/1000000000000000000:ℚ) (3583741197395,3589025747635), powerIntervalFromScaled (749870444489302759/1000000000000000000:ℚ) (6571136270263,6575099454998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405), powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128)⟩,⟨powerIntervalFromScaled (240489689528908537/500000000000000000:ℚ) (3438055678200,3443330591410), powerIntervalFromScaled (73816031326613311/100000000000000000:ℚ) (6421986051199,6426071129508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19345386225788,19404031902045), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556)⟩,⟨powerIntervalFromScaled (201039381055108537/500000000000000000:ℚ) (2647295857915,2652352775314), powerIntervalFromScaled (66688956150893311/100000000000000000:ℚ) (5537894889985,5542596251695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72505495951/51394944000:ℚ) (21173963308937,21246953209569), powerIntervalFromScaled (7528801351/5139494400:ℚ) (22985600897666,23073523314962)⟩,⟨powerIntervalFromScaled (292468235212558537/500000000000000000:ℚ) (4573806935839,4578947255211), powerIntervalFromScaled (85980370874953311/100000000000000000:ℚ) (8022454383995,8024993014080)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741)⟩,⟨powerIntervalFromScaled (600033592587159881/1000000000000000000:ℚ) (4747021915987,4752103253448), powerIntervalFromScaled (740715582784097333/1000000000000000000:ℚ) (6454440218312,6458499192451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21965656661918,22045087396684)⟩,⟨powerIntervalFromScaled (529335815614959881/1000000000000000000:ℚ) (3953689044649,3958960598806), powerIntervalFromScaled (673946848478397333/1000000000000000000:ℚ) (5623588811129,5628238821906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7528801351/5139494400:ℚ) (22985600897666,23073523314962), powerIntervalFromScaled (153358544579/102789888000:ℚ) (23921672274187,24017572598426)⟩,⟨powerIntervalFromScaled (720674911718759881/1000000000000000000:ℚ) (6201292968335,6205549255804), powerIntervalFromScaled (871195368652597333/1000000000000000000:ℚ) (8177972211262,8180334524244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312)⟩,⟨powerIntervalFromScaled (636849051855374001/1000000000000000000:ℚ) (5177796717135,5182692706855), powerIntervalFromScaled (782641588995160869/1000000000000000000:ℚ) (6994208500511,6997799853335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21965656661918,22045087396684), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621)⟩,⟨powerIntervalFromScaled (570629207382774001/1000000000000000000:ℚ) (4411535470793,4416722507741), powerIntervalFromScaled (720631674726060869/1000000000000000000:ℚ) (6200750264394,6205006959153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153358544579/102789888000:ℚ) (23921672274187,24017572598426), powerIntervalFromScaled (78070531069/51394944000:ℚ) (24878001258066,24982227147888)⟩,⟨powerIntervalFromScaled (766230768609674001/1000000000000000000:ℚ) (6781308883793,6785092084263), powerIntervalFromScaled (922229831352760869/1000000000000000000:ℚ) (8886082549165,8887589577485)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402)⟩,⟨powerIntervalFromScaled (168193798450329767/250000000000000000:ℚ) (5609333230536,5613991914494), powerIntervalFromScaled (205928185492230251/250000000000000000:ℚ) (7535998835898,7539060666014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572)⟩,⟨powerIntervalFromScaled (152821522514804767/250000000000000000:ℚ) (4877435534059,4882466458257), powerIntervalFromScaled (191679965396480251/250000000000000000:ℚ) (6787623974036,6791401620400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78070531069/51394944000:ℚ) (24878001258066,24982227147888), powerIntervalFromScaled (158923579697/102789888000:ℚ) (25854653524654,25967557483365)⟩,⟨powerIntervalFromScaled (202791083848704767/250000000000000000:ℚ) (7369120506943,7372351585685), powerIntervalFromScaled (243170673291305251/250000000000000000:ℚ) (9604027284484,9604584475085)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730)⟩,⟨powerIntervalFromScaled (367407750395686927/500000000000000000:ℚ) (6379581828541,6383700659463), powerIntervalFromScaled (818210210102642107/1000000000000000000:ℚ) (7462677306888,7465814159864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572), powerIntervalFromScaled (102953149683/68526592000:ℚ) (24287426452812,24386490429338)⟩,⟨powerIntervalFromScaled (339155630768736927/500000000000000000:ℚ) (5676790842134,5681408027621), powerIntervalFromScaled (763823110263442107/1000000000000000000:ℚ) (6750248548302,6754058943311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158923579697/102789888000:ℚ) (25854653524654,25967557483365), powerIntervalFromScaled (320629676953/205579776000:ℚ) (26350621151121,26467997831097)⟩,⟨powerIntervalFromScaled (441240098889286927/500000000000000000:ℚ) (8332954133020,8335136516284), powerIntervalFromScaled (971973850439342107/1000000000000000000:ℚ) (9593819532620,9594390781538)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262)⟩,⟨powerIntervalFromScaled (376327150222360057/500000000000000000:ℚ) (6606751931471,6610685286592), powerIntervalFromScaled (837525479838306491/1000000000000000000:ℚ) (7721043922165,7723911885504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (24287426452812,24386490429338), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136)⟩,⟨powerIntervalFromScaled (349369096881860057/500000000000000000:ℚ) (5927875967698,5932328688465), powerIntervalFromScaled (785809230725706491/1000000000000000000:ℚ) (7035540366045,7039093387381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320629676953/205579776000:ℚ) (26350621151121,26467997831097), powerIntervalFromScaled (1189015421/755808000:ℚ) (26851693796415,26973633114085)⟩,⟨powerIntervalFromScaled (452528831797310057/500000000000000000:ℚ) (8645755912980,8647562627208), powerIntervalFromScaled (996151558020606491/1000000000000000000:ℚ) (9943911762270,9943992074260)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414)⟩,⟨powerIntervalFromScaled (770263687964875209/1000000000000000000:ℚ) (6833436463871,6837173566375), powerIntervalFromScaled (856615588602901391/1000000000000000000:ℚ) (7979098954013,7981685970762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25251571526049,25359096200288)⟩,⟨powerIntervalFromScaled (718999726323075209/1000000000000000000:ℚ) (6180277229938,6184549239527), powerIntervalFromScaled (807635429190301391/1000000000000000000:ℚ) (7322402570138,7325680064367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1189015421/755808000:ℚ) (26851693796415,26973633114085), powerIntervalFromScaled (326194712071/205579776000:ℚ) (27357879406901,27484471868267)⟩,⟨powerIntervalFromScaled (927473154981375209/1000000000000000000:ℚ) (8959875324472,8961288451298), powerIntervalFromScaled (1020172995988201391/1000000000000000000:ℚ) (10295192549693,10295623244093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192)⟩,⟨powerIntervalFromScaled (393820912355767077/500000000000000000:ℚ) (7059487269071,7063017922359), powerIntervalFromScaled (87547853044698169/100000000000000000:ℚ) (8236687903927,8238982540997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25251571526049,25359096200288), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717)⟩,⟨powerIntervalFromScaled (369547088915117077/500000000000000000:ℚ) (6433840985709,6437916555841), powerIntervalFromScaled (82929986689948169/100000000000000000:ℚ) (7610677807960,7613662174429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326194712071/205579776000:ℚ) (27357879406901,27484471868267), powerIntervalFromScaled (32897722963/20557977600:ℚ) (27869185873079,28000522570298)⟩,⟨powerIntervalFromScaled (474862482957717077/500000000000000000:ℚ) (9275164936308,9276167125684), powerIntervalFromScaled (104403629985758169/100000000000000000:ℚ) (10647840435545,10648801604963)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890)⟩,⟨powerIntervalFromScaled (201196727271026909/250000000000000000:ℚ) (7284760242552,7288074824490), powerIntervalFromScaled (894112340143935531/1000000000000000000:ℚ) (8493660188967,8495651631731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26236064909191,26352404633962)⟩,⟨powerIntervalFromScaled (189754975608076909/250000000000000000:ℚ) (6688418237239,6692282155827), powerIntervalFromScaled (850800744251135531/1000000000000000000:ℚ) (7900213109523,7902887298501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32897722963/20557977600:ℚ) (27869185873079,28000522570298), powerIntervalFromScaled (331759747189/205579776000:ℚ) (28385621030448,28521793638462)⟩,⟨powerIntervalFromScaled (242952856573951909/250000000000000000:ℚ) (9591481010247,9592055477632), powerIntervalFromScaled (1067739644701135531/1000000000000000000:ℚ) (11001787523379,11003298038065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774)⟩,⟨powerIntervalFromScaled (51356073443035683/62500000000000000:ℚ) (7509115140474,7512204597432), powerIntervalFromScaled (912515091594590491/1000000000000000000:ℚ) (8749868964708,8751547011389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26236064909191,26352404633962), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165)⟩,⟨powerIntervalFromScaled (48673455525341933/62500000000000000:ℚ) (6943864340223,6947501909070), powerIntervalFromScaled (872136299233690491/1000000000000000000:ℚ) (8190859626751,8193207137293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331759747189/205579776000:ℚ) (28385621030448,28521793638462), powerIntervalFromScaled (83635566187/51394944000:ℚ) (28907192660348,29048293433565)⟩,⟨powerIntervalFromScaled (62108181283198183/62500000000000000:ℚ) (9908683307914,9908813831278), powerIntervalFromScaled (1091281243573690491/1000000000000000000:ℚ) (11356888989395,11358967123828)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263)⟩,⟨powerIntervalFromScaled (106707432054207947/125000000000000000:ℚ) (7938964417074,7941595924688), powerIntervalFromScaled (453322689587389859/500000000000000000:ℚ) (8667889138213,8669668648979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165), powerIntervalFromScaled (216108863749/137053184000:ℚ) (26987827278284,27111013703494)⟩,⟨powerIntervalFromScaled (101705915284870447/125000000000000000:ℚ) (7402047835098,7405245944271), powerIntervalFromScaled (433878845198939859/500000000000000000:ℚ) (8130942488603,8133358572311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83635566187/51394944000:ℚ) (28907192660348,29048293433565), powerIntervalFromScaled (134373409411/82231910400:ℚ) (29169907069559,29313506700968)⟩,⟨powerIntervalFromScaled (128846293956807947/125000000000000000:ℚ) (10451338805736,10452002273742), powerIntervalFromScaled (544003495072639859/500000000000000000:ℚ) (11307288748482,11309286625870)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757)⟩,⟨powerIntervalFromScaled (431039110657047933/500000000000000000:ℚ) (8053430731460,8055934584572), powerIntervalFromScaled (915528611056110239/1000000000000000000:ℚ) (8792051701360,8793677109797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (216108863749/137053184000:ℚ) (26987827278284,27111013703494), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032)⟩,⟨powerIntervalFromScaled (411772624000247933/500000000000000000:ℚ) (7533763645198,7536827777543), powerIntervalFromScaled (878148520683610239/1000000000000000000:ℚ) (8273356215996,8275608284251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134373409411/82231910400:ℚ) (29169907069559,29313506700968), powerIntervalFromScaled (337324782307/205579776000:ℚ) (29433908490783,29580030259804)⟩,⟨powerIntervalFromScaled (520876613563997933/500000000000000000:ℚ) (10613940780206,10614850215913), powerIntervalFromScaled (1099503060760810239/1000000000000000000:ℚ) (11481737237673,11484018764324)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766)⟩,⟨powerIntervalFromScaled (5440234397823313/6250000000000000:ℚ) (8167596786707,8169970995702), powerIntervalFromScaled (231088207208553127/250000000000000000:ℚ) (8915937779699,8917406922603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032), powerIntervalFromScaled (43592775091/27410636800:ℚ) (27495394415880,27623258516205)⟩,⟨powerIntervalFromScaled (10173338696099/12207031250000:ℚ) (7665627101220,7668553797575), powerIntervalFromScaled (222124212944528127/250000000000000000:ℚ) (8415957831820,8418042145157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337324782307/205579776000:ℚ) (29433908490783,29580030259804), powerIntervalFromScaled (677432082173/411159552000:ℚ) (29699197881818,29847865139391)⟩,⟨powerIntervalFromScaled (6579335365397063/6250000000000000:ℚ) (10776694496375,10777853721944), powerIntervalFromScaled (277739378524178127/250000000000000000:ℚ) (11656384549060,11658953872506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046)⟩,⟨powerIntervalFromScaled (21968427346148559/25000000000000000:ℚ) (8281446272972,8283688917931), powerIntervalFromScaled (466558903342917961/500000000000000000:ℚ) (9039530414553,9040841202102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43592775091/27410636800:ℚ) (27495394415880,27623258516205), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776)⟩,⟨powerIntervalFromScaled (21080277633431059/25000000000000000:ℚ) (7797621517559,7800407382780), powerIntervalFromScaled (449401238929417961/500000000000000000:ℚ) (8558730174987,8560643060762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (677432082173/411159552000:ℚ) (29699197881818,29847865139391), powerIntervalFromScaled (170053649933/102789888000:ℚ) (29965776197230,30117012365614)⟩,⟨powerIntervalFromScaled (26589786298276059/25000000000000000:ℚ) (10939583607514,10940996375257), powerIntervalFromScaled (561185070671317961/500000000000000000:ℚ) (11831213812723,11834075007867)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618)⟩,⟨powerIntervalFromScaled (88697678424665571/100000000000000000:ℚ) (8394963083802,8397072314090), powerIntervalFromScaled (470911660442317129/500000000000000000:ℚ) (9162812848271,9163963263629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776), powerIntervalFromScaled (219818887161/137053184000:ℚ) (28008084529635,28140717554875)⟩,⟨powerIntervalFromScaled (85297865703075571/100000000000000000:ℚ) (7929730424203,7932372126969), powerIntervalFromScaled (454532597555167129/500000000000000000:ℚ) (8701656295360,8703394147565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170053649933/102789888000:ℚ) (29965776197230,30117012365614), powerIntervalFromScaled (682997117291/411159552000:ℚ) (30233644388375,30387472960953)⟩,⟨powerIntervalFromScaled (107444641568735571/100000000000000000:ℚ) (11102591947295,11104261939891), powerIntervalFromScaled (566870367859067129/500000000000000000:ℚ) (12006208336797,12009365406114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788)⟩,⟨powerIntervalFromScaled (895156369119590071/1000000000000000000:ℚ) (8508131312197,8510105346047), powerIntervalFromScaled (118808643720419777/125000000000000000:ℚ) (9285768520423,9286756619346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (28008084529635,28140717554875), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030)⟩,⟨powerIntervalFromScaled (862702373867690071/1000000000000000000:ℚ) (8061937561075,8064431833679), powerIntervalFromScaled (114910600210944777/125000000000000000:ℚ) (8844719448361,8846278727439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (682997117291/411159552000:ℚ) (30233644388375,30387472960953), powerIntervalFromScaled (13715592697/8223191040:ℚ) (30502803403422,30659247944502)⟩,⟨powerIntervalFromScaled (1085258359741690071/1000000000000000000:ℚ) (11265703525770,11267634356485), powerIntervalFromScaled (143133636554344777/125000000000000000:ℚ) (12181351603579,12184808477315)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167)⟩,⟨powerIntervalFromScaled (451637822305768967/500000000000000000:ℚ) (8620935246826,8622772370921), powerIntervalFromScaled (959055073677062883/1000000000000000000:ℚ) (9408381064148,9409204974578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28525905440344,28663399222187)⟩,⟨powerIntervalFromScaled (436191035224018967/500000000000000000:ℚ) (8194226872630,8196570510771), powerIntervalFromScaled (929461097679062883/1000000000000000000:ℚ) (8987903089816,8989280322464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13715592697/8223191040:ℚ) (30502803403422,30659247944502), powerIntervalFromScaled (688562152409/411159552000:ℚ) (30773254187378,30932338332001)⟩,⟨powerIntervalFromScaled (548013547960768967/500000000000000000:ℚ) (11428902525493,11431097738410), powerIntervalFromScaled (1156355008660462883/1000000000000000000:ℚ) (12356627265793,12360387802172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691)⟩,⟨powerIntervalFromScaled (911334408717393181/1000000000000000000:ℚ) (8733359368405,8735057937455), powerIntervalFromScaled (483790437483665059/500000000000000000:ℚ) (9530634302649,9531292224312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28525905440344,28663399222187), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746)⟩,⟨powerIntervalFromScaled (882017563136693181/1000000000000000000:ℚ) (8326582502690,8328772365259), powerIntervalFromScaled (469796942536415059/500000000000000000:ℚ) (9131190871032,9132382650004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (688562152409/411159552000:ℚ) (30773254187378,30932338332001), powerIntervalFromScaled (43209041873/25697472000:ℚ) (31044997682114,31206745135854)⟩,⟨powerIntervalFromScaled (1106752437840093181/1000000000000000000:ℚ) (11592173297816,11594636368058), powerIntervalFromScaled (583799141741815059/500000000000000000:ℚ) (12532019142987,12536087128416)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636)⟩,⟨powerIntervalFromScaled (919332461246918233/1000000000000000000:ℚ) (8845388346203,8846946782519), powerIntervalFromScaled (244011584481582311/250000000000000000:ℚ) (9652512245808,9653002449803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746), powerIntervalFromScaled (223528910573/137053184000:ℚ) (29048864914870,29191311863580)⟩,⟨powerIntervalFromScaled (891608670031218233/1000000000000000000:ℚ) (8458988789508,8461021798368), powerIntervalFromScaled (237420741930182311/250000000000000000:ℚ) (9274566634065,9275569617971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43209041873/25697472000:ℚ) (31044997682114,31206745135854), powerIntervalFromScaled (40831011031/24185856000:ℚ) (31318034826381,31482469365159)⟩,⟨powerIntervalFromScaled (1117434200864118233/1000000000000000000:ℚ) (11755500359306,11758234693273), powerIntervalFromScaled (294699679469657311/250000000000000000:ℚ) (12707511218070,12711890367353)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640)⟩,⟨powerIntervalFromScaled (927269603794128271/1000000000000000000:ℚ) (8957007034714,8958423827772), powerIntervalFromScaled (39378049950530771/40000000000000000:ℚ) (9773999086958,9774319915340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (29048864914870,29191311863580), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068)⟩,⟨powerIntervalFromScaled (901155210931628271/1000000000000000000:ℚ) (8591430261050,8593303400813), powerIntervalFromScaled (38389126052242771/40000000000000000:ℚ) (9418014407215,9418825320312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40831011031/24185856000:ℚ) (31318034826381,31482469365159), powerIntervalFromScaled (348454852543/205579776000:ℚ) (31592366555838,31759512025729)⟩,⟨powerIntervalFromScaled (1128072202082728271/1000000000000000000:ℚ) (11918868388309,11921877323908), powerIntervalFromScaled (47598244586886771/40000000000000000:ℚ) (12883087633978,12887781590531)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720)⟩,⟨powerIntervalFromScaled (18702912794104743/20000000000000000:ℚ) (9068200470420,9069474176436), powerIntervalFromScaled (496397697785570263/500000000000000000:ℚ) (9895079199763,9895229065130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29576970666961,29724463768116)⟩,⟨powerIntervalFromScaled (18213140146192743/20000000000000000:ℚ) (8723891630468,8725601948268), powerIntervalFromScaled (484864621655370263/500000000000000000:ℚ) (9561518400694,9562134032676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348454852543/205579776000:ℚ) (31592366555838,31759512025729), powerIntervalFromScaled (139938444529/82231910400:ℚ) (31867993803076,32037874120115)⟩,⟨powerIntervalFromScaled (22773325205540743/20000000000000000:ℚ) (12082262221644,12085549028526), powerIntervalFromScaled (600535139255320263/500000000000000000:ℚ) (13058732690470,13063745026537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292)⟩,⟨powerIntervalFromScaled (942960374049356541/1000000000000000000:ℚ) (9178953868718,9180083110203), powerIntervalFromScaled (250269642073580017/250000000000000000:ℚ) (10015714520291,10015737135230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29576970666961,29724463768116), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187)⟩,⟨powerIntervalFromScaled (920113882279256541/1000000000000000000:ℚ) (8856357791770,8857902397033), powerIntervalFromScaled (244921513245955017/250000000000000000:ℚ) (9705063002481,9705480208264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139938444529/82231910400:ℚ) (31867993803076,32037874120115), powerIntervalFromScaled (175618685051/102789888000:ℚ) (32144917497635,32317556647633)⟩,⟨powerIntervalFromScaled (1149216195890756541/1000000000000000000:ℚ) (12245666851416,12249234731218), powerIntervalFromScaled (303035253957105017/250000000000000000:ℚ) (13234430841037,13239765057910)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186)⟩,⟨powerIntervalFromScaled (950713613589022763/1000000000000000000:ℚ) (9289252620941,9290236086264), powerIntervalFromScaled (1009300558696353797/1000000000000000000:ℚ) (10135761075969,10135957618798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187), powerIntervalFromScaled (45447786797/27410636800:ℚ) (30110230358048,30262863169323)⟩,⟨powerIntervalFromScaled (929525660569022763/1000000000000000000:ℚ) (8988813815682,8990189879890), powerIntervalFromScaled (989598391310053797/1000000000000000000:ℚ) (9848632774338,9848848473839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (175618685051/102789888000:ℚ) (32144917497635,32317556647633), powerIntervalFromScaled (705257257763/411159552000:ℚ) (32423138566028,32598560604383)⟩,⟨powerIntervalFromScaled (1159721831001222763/1000000000000000000:ℚ) (12409067421949,12412919508532), powerIntervalFromScaled (1223168134816053797/1000000000000000000:ℚ) (13410166689913,13415826218155)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666)⟩,⟨powerIntervalFromScaled (958405166750998077/1000000000000000000:ℚ) (9399082291493,9399918734437), powerIntervalFromScaled (127182645041269447/125000000000000000:ℚ) (10255353698559,10255725547603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (30110230358048,30262863169323), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173)⟩,⟨powerIntervalFromScaled (938892168492898077/1000000000000000000:ℚ) (9121244945655,9122449702109), powerIntervalFromScaled (124933258872606947/125000000000000000:ℚ) (9992212448001,9992223625919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (705257257763/411159552000:ℚ) (32423138566028,32598560604383), powerIntervalFromScaled (354019887661/205579776000:ℚ) (32702657931767,32880886983277)⟩,⟨powerIntervalFromScaled (1170182989290898077/1000000000000000000:ℚ) (12572449226821,12576588586517), powerIntervalFromScaled (154268930673906947/125000000000000000:ℚ) (13585924989223,13591913188894)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447)⟩,⟨powerIntervalFromScaled (966034843599589053/1000000000000000000:ℚ) (9508428615114,9509116854427), powerIntervalFromScaled (512780084253558497/500000000000000000:ℚ) (10374477523023,10375025987774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30648651598029,30806518246018)⟩,⟨powerIntervalFromScaled (948213233924289053/1000000000000000000:ℚ) (9253636594063,9254667337640), powerIntervalFromScaled (504644453182108497/500000000000000000:ℚ) (10135590627098,10135786921517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354019887661/205579776000:ℚ) (32702657931767,32880886983277), powerIntervalFromScaled (710822292881/411159552000:ℚ) (32983476515378,33164536774056)⟩,⟨powerIntervalFromScaled (1180599496020989053/1000000000000000000:ℚ) (12735797706028,12740227337886), powerIntervalFromScaled (622545379584008497/500000000000000000:ℚ) (13761690636189,13768010797076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712)⟩,⟨powerIntervalFromScaled (97360245580802663/100000000000000000:ℚ) (9617277494211,9617816413160), powerIntervalFromScaled (51679869013395433/50000000000000000:ℚ) (10493117850318,10493844171867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30648651598029,30806518246018), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793)⟩,⟨powerIntervalFromScaled (95748868626872663/100000000000000000:ℚ) (9385974338534,9386828425446), powerIntervalFromScaled (50953335673800433/50000000000000000:ℚ) (10278934602531,10279341255704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (710822292881/411159552000:ℚ) (32983476515378,33164536774056), powerIntervalFromScaled (17840120261/10278988800:ℚ) (33265595234427,33449510963317)⟩,⟨powerIntervalFromScaled (119097117800362663/100000000000000000:ℚ) (12899098443221,12903821279254), powerIntervalFromScaled (62799294471420433/50000000000000000:ℚ) (13937448670472,13944104012317)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131)⟩,⟨powerIntervalFromScaled (245276954158249851/250000000000000000:ℚ) (9725614996324,9726003542237), powerIntervalFromScaled (520786297177248209/500000000000000000:ℚ) (10611260144916,10612165496395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116)⟩,⟨powerIntervalFromScaled (241679589109549851/250000000000000000:ℚ) (9518243918434,9518918765975), powerIntervalFromScaled (514399654976498209/500000000000000000:ℚ) (10422240836546,10422860670802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17840120261/10278988800:ℚ) (33265595234427,33449510963317), powerIntervalFromScaled (716387327999/411159552000:ℚ) (33549015003538,33735810534534)⟩,⟨powerIntervalFromScaled (300324465894124851/250000000000000000:ℚ) (13062337163062,13067356068500), powerIntervalFromScaled (633418325547398209/500000000000000000:ℚ) (14113184271591,14120177944326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876)⟩,⟨powerIntervalFromScaled (494275370444106227/500000000000000000:ℚ) (9833427351659,9833664535474), powerIntervalFromScaled (131185701397691503/125000000000000000:ℚ) (10728890032402,10729975519423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116), powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306)⟩,⟨powerIntervalFromScaled (487951038413006227/500000000000000000:ℚ) (9650431231488,9650924317788), powerIntervalFromScaled (129810814378066503/125000000000000000:ℚ) (10565494769385,10566330543197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (716387327999/411159552000:ℚ) (33549015003538,33735810534534), powerIntervalFromScaled (359584922779/205579776000:ℚ) (33833736734416,34023436468078)⟩,⟨powerIntervalFromScaled (605789691288456227/500000000000000000:ℚ) (13225499728657,13230817502197), powerIntervalFromScaled (159705357587716503/125000000000000000:ℚ) (14288882756424,14296217840405)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638)⟩,⟨powerIntervalFromScaled (995931044919386627/1000000000000000000:ℚ) (9940700950728,9940785846533), powerIntervalFromScaled (1057336232809748127/1000000000000000000:ℚ) (10845993297176,10847259958278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414)⟩,⟨powerIntervalFromScaled (985039681282386627/1000000000000000000:ℚ) (9782522330541,9782831194313), powerIntervalFromScaled (1048128149487348127/1000000000000000000:ℚ) (10708681994091,10709736402312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (359584922779/205579776000:ℚ) (33833736734416,34023436468078), powerIntervalFromScaled (721952363117/411159552000:ℚ) (34119761335867,34312389741242)⟩,⟨powerIntervalFromScaled (1221815566317586627/1000000000000000000:ℚ) (13388572139096,13394191513158), powerIntervalFromScaled (1288404336370148127/1000000000000000000:ℚ) (14464529576819,14472209083064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646)⟩,⟨powerIntervalFromScaled (250812136644829879/250000000000000000:ℚ) (10047354086629,10047422342063), powerIntervalFromScaled (1065124262918763867/1000000000000000000:ℚ) (10962555880220,10964004687312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241)⟩,⟨powerIntervalFromScaled (248532751272504879/250000000000000000:ℚ) (9914503420426,9914625660708), powerIntervalFromScaled (1057724035678263867/1000000000000000000:ℚ) (10851788253477,10853063927582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721952363117/411159552000:ℚ) (34119761335867,34312389741242), powerIntervalFromScaled (181183720169/102789888000:ℚ) (34407089713819,34602671328260)⟩,⟨powerIntervalFromScaled (308001561890454879/250000000000000000:ℚ) (13551540527051,13557464168036), powerIntervalFromScaled (1299120897780163867/1000000000000000000:ℚ) (14640110317243,14648137187673)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32350162579945,32524853606681)⟩,⟨powerIntervalFromScaled (1010503065204063511/1000000000000000000:ℚ) (10153356022347,10153578230011), powerIntervalFromScaled (1072849506781871391/1000000000000000000:ℚ) (11078563876957,11080195735773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364)⟩,⟨powerIntervalFromScaled (1003175884941163511/1000000000000000000:ℚ) (10046294130867,10046360854975), powerIntervalFromScaled (1067273997450171391/1000000000000000000:ℚ) (10994799437245,10996298945575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (181183720169/102789888000:ℚ) (34407089713819,34602671328260), powerIntervalFromScaled (145503479647/82231910400:ℚ) (34695722771340,34894282200331)⟩,⟨powerIntervalFromScaled (1242151260500663511/1000000000000000000:ℚ) (13714391156488,13720621665034), powerIntervalFromScaled (1309792366146871391/1000000000000000000:ℚ) (14815610692565,14823987800244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32350162579945,32524853606681), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093)⟩,⟨powerIntervalFromScaled (508847210794700849/500000000000000000:ℚ) (10258778573500,10259155472630), powerIntervalFromScaled (1080511771239769141/1000000000000000000:ℚ) (11194003535173,11195819285721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158)⟩,⟨powerIntervalFromScaled (506087079457050849/500000000000000000:ℚ) (10177823164526,10178081134106), powerIntervalFromScaled (1076777860146269141/1000000000000000000:ℚ) (11137701579178,11139427427187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145503479647/82231910400:ℚ) (34695722771340,34894282200331), powerIntervalFromScaled (365149957897/205579776000:ℚ) (34985661408659,35187223325636)⟩,⟨powerIntervalFromScaled (626125220364450849/500000000000000000:ℚ) (13877110420422,13883650331664), powerIntervalFromScaled (1320418564194069141/1000000000000000000:ℚ) (14991016545854,14999746695234)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32872669379842,33052611154819)⟩,⟨powerIntervalFromScaled (204964487593437951/200000000000000000:ℚ) (10363608811080,10364141079623), powerIntervalFromScaled (1088110864676988829/1000000000000000000:ℚ) (11308861253031,11310861670050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822)⟩,⟨powerIntervalFromScaled (204225133290257951/200000000000000000:ℚ) (10309199464473,10309650901065), powerIntervalFromScaled (1086235450577288829/1000000000000000000:ℚ) (11280480854474,11282435484974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (365149957897/205579776000:ℚ) (34985661408659,35187223325636), powerIntervalFromScaled (733082433353/411159552000:ℚ) (35276906523187,35481495669363)⟩,⟨powerIntervalFromScaled (252460725044557951/200000000000000000:ℚ) (14039684838762,14046536622595), powerIntervalFromScaled (1330999316131388829/1000000000000000000:ℚ) (15166313846300,15175399773467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32872669379842,33052611154819), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515943468991987231/500000000000000000:ℚ) (10467833955298,10468522210378), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515015124168787231/500000000000000000:ℚ) (10440409873869,10441056939738), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (733082433353/411159552000:ℚ) (35276906523187,35481495669363), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35569459009537,35777100193725)⟩,⟨powerIntervalFromScaled (636155326159237231/500000000000000000:ℚ) (14202101056238,14209267117581), powerIntervalFromScaled (1341534447629707491/1000000000000000000:ℚ) (15341488687169,15350933060089)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T10Pack4Fast.wy smallRowParametersB8T10Pack4Fast.wz smallRowParametersB8T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)]⟩,(5981863273129/8000000000000:ℚ),(5575391273129/8000000000000:ℚ),(-20969/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (747574441/6424368000:ℚ) (89981791533,91938284391)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (89981791533,91938284391), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (212852270006660057/500000000000000000:ℚ) (2877229246324,2882380645140), powerIntervalFromScaled (871556944379102759/1000000000000000000:ℚ) (8182923762784,8185280391875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (193179821151610057/500000000000000000:ℚ) (2497689407694,2502669585489), powerIntervalFromScaled (850364095063102759/1000000000000000000:ℚ) (7894299357636,7896980036179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (182006200312910057/500000000000000000:ℚ) (2289777718646,2294629684092), powerIntervalFromScaled (845486821205402759/1000000000000000000:ℚ) (7828338822931,7831091452689)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897)⟩,⟨powerIntervalFromScaled (92434005767299271/125000000000000000:ℚ) (6438639784663,6442711497035), powerIntervalFromScaled (422297590631815701/500000000000000000:ℚ) (7816299062812,7819064739971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479)⟩,⟨powerIntervalFromScaled (87390524885024271/125000000000000000:ℚ) (5932653499163,5937102940526), powerIntervalFromScaled (402727081551815701/500000000000000000:ℚ) (7293572329030,7296878253680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257)⟩,⟨powerIntervalFromScaled (83779367325299271/125000000000000000:ℚ) (5578464929673,5583142215739), powerIntervalFromScaled (391599447453565701/500000000000000000:ℚ) (7001474759007,7005059398375)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897), powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584)⟩,⟨powerIntervalFromScaled (155951330950247449/200000000000000000:ℚ) (6956632147737,6960258045126), powerIntervalFromScaled (52046468346392401/62500000000000000:ℚ) (7656821415134,7659757391311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837)⟩,⟨powerIntervalFromScaled (147898664385187449/200000000000000000:ℚ) (6438910013383,6442981508365), powerIntervalFromScaled (49534430904823651/62500000000000000:ℚ) (7123761058427,7127231100553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377)⟩,⟨powerIntervalFromScaled (141398037954387449/200000000000000000:ℚ) (6030272806094,6034654036795), powerIntervalFromScaled (47734164099117401/62500000000000000:ℚ) (6749262582023,6753073836932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972)⟩,⟨powerIntervalFromScaled (195774030061771751/250000000000000000:ℚ) (7000134585387,7003720463785), powerIntervalFromScaled (13054504721914327/15625000000000000:ℚ) (7693663820236,7696560873690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837), powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508)⟩,⟨powerIntervalFromScaled (185829968673371751/250000000000000000:ℚ) (6487569898445,6491601983588), powerIntervalFromScaled (12427429249645577/15625000000000000:ℚ) (7160563138935,7163998101114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377), powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624)⟩,⟨powerIntervalFromScaled (176742817295471751/250000000000000000:ℚ) (6030037395389,6034418793323), powerIntervalFromScaled (23841576148938029/31250000000000000:ℚ) (6738743888385,6742564304185)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834)⟩,⟨powerIntervalFromScaled (159106649910118207/200000000000000000:ℚ) (7162897971642,7166330699077), powerIntervalFromScaled (205719203678130681/250000000000000000:ℚ) (7524845544861,7527918853305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2370564584509,2386197299760)⟩,⟨powerIntervalFromScaled (151230815451598207/200000000000000000:ℚ) (6651612623304,6655508013895), powerIntervalFromScaled (195801682762955681/250000000000000000:ℚ) (7001576945038,7005161489917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2753522478359,2769785978301)⟩,⟨powerIntervalFromScaled (143559041880778207/200000000000000000:ℚ) (6165180050783,6169463291482), powerIntervalFromScaled (186731714457155681/250000000000000000:ℚ) (6533542989752,6537537359960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476)⟩,⟨powerIntervalFromScaled (793939265452819711/1000000000000000000:ℚ) (7141972014141,7145424731484), powerIntervalFromScaled (821135362558657037/1000000000000000000:ℚ) (7501627053183,7504724180660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2370564584509,2386197299760), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328)⟩,⟨powerIntervalFromScaled (755060817567619711/1000000000000000000:ℚ) (6637588796648,6641496102044), powerIntervalFromScaled (781850485017357037/1000000000000000000:ℚ) (6983898014648,6987498874970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2753522478359,2769785978301), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929)⟩,⟨powerIntervalFromScaled (714632988007519711/1000000000000000000:ℚ) (6125600695696,6129913128149), powerIntervalFromScaled (743554695632357037/1000000000000000000:ℚ) (6490559719637,6494589366196)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493)⟩,⟨powerIntervalFromScaled (791284900330133409/1000000000000000000:ℚ) (7107168042843,7110653812400), powerIntervalFromScaled (818336740066351489/1000000000000000000:ℚ) (7464360791617,7467495933597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572)⟩,⟨powerIntervalFromScaled (753011761922233409/1000000000000000000:ℚ) (6611329550296,6615259051460), powerIntervalFromScaled (779540999423951489/1000000000000000000:ℚ) (6953825788807,6957454254462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3056243112111,3072830733716)⟩,⟨powerIntervalFromScaled (710456016107833409/1000000000000000000:ℚ) (6073443456950,6077793797197), powerIntervalFromScaled (739169923326751489/1000000000000000000:ℚ) (6434802837577,6438877634887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511)⟩,⟨powerIntervalFromScaled (787572388504176779/1000000000000000000:ℚ) (7058579464790,7062110968158), powerIntervalFromScaled (814483426236216351/1000000000000000000:ℚ) (7413145942418,7416332891856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833)⟩,⟨powerIntervalFromScaled (750010049271976779/1000000000000000000:ℚ) (6572920881830,6576882578457), powerIntervalFromScaled (776281743430016351/1000000000000000000:ℚ) (6911455935015,6915122978031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3056243112111,3072830733716), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505)⟩,⟨powerIntervalFromScaled (705267182404776779/1000000000000000000:ℚ) (6008846939260,6013243336621), powerIntervalFromScaled (733775737595416351/1000000000000000000:ℚ) (6366418128875,6370547355614)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602)⟩,⟨powerIntervalFromScaled (383766602039370491/500000000000000000:ℚ) (6798129814049,6801898201880), powerIntervalFromScaled (818389588238827123/1000000000000000000:ℚ) (7465063973391,7468198400537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152)⟩,⟨powerIntervalFromScaled (365856207461870491/500000000000000000:ℚ) (6340321208400,6344470929228), powerIntervalFromScaled (780887843661727123/1000000000000000000:ℚ) (6971358329444,6974970723419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3542677600221,3559503938347)⟩,⟨powerIntervalFromScaled (341208357002120491/500000000000000000:ℚ) (5726979701414,5731565264728), powerIntervalFromScaled (736186997795927123/1000000000000000000:ℚ) (6396958444613,6401063492971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054)⟩,⟨powerIntervalFromScaled (47117312670157877/62500000000000000:ℚ) (6622413870885,6626334021184), powerIntervalFromScaled (804314111038385881/1000000000000000000:ℚ) (7278518266043,7281838971058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (45014370032064127/62500000000000000:ℚ) (6195708222871,6199968698337), powerIntervalFromScaled (768533579459585881/1000000000000000000:ℚ) (6811058538493,6814815500600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3542677600221,3559503938347), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702)⟩,⟨powerIntervalFromScaled (41633854872357877/62500000000000000:ℚ) (5528837904882,5533544583188), powerIntervalFromScaled (719262278315985881/1000000000000000000:ℚ) (6183569546197,6187839099531)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002)⟩,⟨powerIntervalFromScaled (700139325447331759/1000000000000000000:ℚ) (5945223345065,5949664131846), powerIntervalFromScaled (797679752124029659/1000000000000000000:ℚ) (7191107837386,7194513478070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697)⟩,⟨powerIntervalFromScaled (672161184177831759/1000000000000000000:ℚ) (5601867090312,5606530295977), powerIntervalFromScaled (764054779167929659/1000000000000000000:ℚ) (6753235275454,6757043064362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4633821524217,4650125712384)⟩,⟨powerIntervalFromScaled (607761422209131759/1000000000000000000:ℚ) (4836466047143,4841513354295), powerIntervalFromScaled (709970295291129659/1000000000000000000:ℚ) (6067387440787,6071742140997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385)⟩,⟨powerIntervalFromScaled (64801185165885459/100000000000000000:ℚ) (5310716385581,5315544590956), powerIntervalFromScaled (744869664261174121/1000000000000000000:ℚ) (6507310356100,6511326303837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314)⟩,⟨powerIntervalFromScaled (62750334356595459/100000000000000000:ℚ) (5067332094269,5072280695983), powerIntervalFromScaled (716885465604874121/1000000000000000000:ℚ) (6153785199893,6158076882340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4633821524217,4650125712384), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5450342059266,5465467342086)⟩,⟨powerIntervalFromScaled (55181188538875459/100000000000000000:ℚ) (4200940961563,4206175801401), powerIntervalFromScaled (652438614513674121/1000000000000000000:ℚ) (5363720079025,5368519916043)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (339494097531562769/500000000000000000:ℚ) (5685056737297,5689668758394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (329229376545012769/500000000000000000:ℚ) (5436067020225,5440826924294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5450342059266,5465467342086), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (12010891549014927/31250000000000000:ℚ) (2478747032766,2483716591511), powerIntervalFromScaled (291327897036812769/500000000000000000:ℚ) (4547816438483,4552964804058)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (808461307109/1250000000000:ℚ) (5295865478792,5300701496757)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130)⟩,⟨powerIntervalFromScaled (76729793086858537/500000000000000000:ℚ) (649526366766,652081374648), powerIntervalFromScaled (669624516245402759/1000000000000000000:ℚ) (5571055275181,5575736990083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (445538790480802759/1000000000000000000:ℚ) (3074849289512,3080060701715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556)⟩,⟨powerIntervalFromScaled (118679242865258537/500000000000000000:ℚ) (1227137381373,1230839592955), powerIntervalFromScaled (739613307788002759/1000000000000000000:ℚ) (6440434048461,6444504317103)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203)⟩,⟨powerIntervalFromScaled (411847821847574001/1000000000000000000:ℚ) (2741640599791,2746739619702), powerIntervalFromScaled (704949410430297333/1000000000000000000:ℚ) (6004898015054,6009297195775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249)⟩,⟨powerIntervalFromScaled (189454724649274001/1000000000000000000:ℚ) (883254619314,886337753770), powerIntervalFromScaled (446649801934897333/1000000000000000000:ℚ) (3086040464355,3091254717907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621)⟩,⟨powerIntervalFromScaled (481284534853774001/1000000000000000000:ℚ) (3441237983796,3446513200883), powerIntervalFromScaled (766062666972097333/1000000000000000000:ℚ) (6779138809235,6782923916333)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203), powerIntervalFromScaled (25230546241/17131648000:ℚ) (23255087244012,23345288659601)⟩,⟨powerIntervalFromScaled (137669673863654767/250000000000000000:ℚ) (4188362596839,4193599819544), powerIntervalFromScaled (177613952697205251/250000000000000000:ℚ) (6073440896611,6077791238703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305)⟩,⟨powerIntervalFromScaled (73607736899954767/250000000000000000:ℚ) (1680342788167,1684651795850), powerIntervalFromScaled (108552532514805251/250000000000000000:ℚ) (2961469528164,2966648818201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572)⟩,⟨powerIntervalFromScaled (152821522514804767/250000000000000000:ℚ) (4877435534059,4882466458257), powerIntervalFromScaled (191679965396480251/250000000000000000:ℚ) (6787623974036,6791401620400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (23255087244012,23345288659601), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219)⟩,⟨powerIntervalFromScaled (297752136441860057/500000000000000000:ℚ) (4694842921852,4699942997198), powerIntervalFromScaled (761056642751542107/1000000000000000000:ℚ) (6714614758463,6718456099640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082)⟩,⟨powerIntervalFromScaled (160752674229260057/500000000000000000:ℚ) (1910415109705,1914961221832), powerIntervalFromScaled (466301990637842107/1000000000000000000:ℚ) (3286092455991,3291347861695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136)⟩,⟨powerIntervalFromScaled (325645982353410057/500000000000000000:ℚ) (5349974826437,5354782092609), powerIntervalFromScaled (812195051443242107/1000000000000000000:ℚ) (7382783410323,7386000834199)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25287963198788,25395810600194)⟩,⟨powerIntervalFromScaled (319968507461217077/500000000000000000:ℚ) (5214460182232,5219337958707), powerIntervalFromScaled (811306869180901391/1000000000000000000:ℚ) (7371009423444,7374238616544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647)⟩,⟨powerIntervalFromScaled (173817221657267077/500000000000000000:ℚ) (2141059175712,2145802915958), powerIntervalFromScaled (497477797926201391/1000000000000000000:ℚ) (3611428921853,3616714331104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717)⟩,⟨powerIntervalFromScaled (345316488104267077/500000000000000000:ℚ) (5827839001856,5832359114301), powerIntervalFromScaled (857041633233201391/1000000000000000000:ℚ) (7984888481685,7987469056561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25287963198788,25395810600194), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347)⟩,⟨powerIntervalFromScaled (42747819835323183/62500000000000000:ℚ) (5745944864495,5750518313936), powerIntervalFromScaled (861193097289635531/1000000000000000000:ℚ) (8041371858874,8043889270765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616)⟩,⟨powerIntervalFromScaled (23300253590510683/62500000000000000:ℚ) (2370893861494,2375798946226), powerIntervalFromScaled (527721656516535531/1000000000000000000:ℚ) (3936114496301,3941387830908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165)⟩,⟨powerIntervalFromScaled (45580991308173183/62500000000000000:ℚ) (6309799511396,6313973005541), powerIntervalFromScaled (901244679871435531/1000000000000000000:ℚ) (8592674542646,8594546166490)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26873300869076,26995437914458)⟩,⟨powerIntervalFromScaled (379334073767247933/500000000000000000:ℚ) (6683897233462,6687765033588), powerIntervalFromScaled (428100055747139859/500000000000000000:ℚ) (7973454300544,7976047592166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918)⟩,⟨powerIntervalFromScaled (214045715488497933/500000000000000000:ℚ) (2900792050165,2905951602912), powerIntervalFromScaled (256346867320139859/500000000000000000:ℚ) (3773682469182,3778966859886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032)⟩,⟨powerIntervalFromScaled (399179378415697933/500000000000000000:ℚ) (7200038741217,7203435773448), powerIntervalFromScaled (446652402975839859/500000000000000000:ℚ) (8482472397779,8484477275341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26873300869076,26995437914458), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354)⟩,⟨powerIntervalFromScaled (19525043766421059/25000000000000000:ℚ) (6972841750007,6976452781260), powerIntervalFromScaled (220054303173253127/250000000000000000:ℚ) (8301801790056,8304020674801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703)⟩,⟨powerIntervalFromScaled (11012688795813559/25000000000000000:ℚ) (3024330229761,3029528084334), powerIntervalFromScaled (131633248406978127/250000000000000000:ℚ) (3923188392961,3928462965213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776)⟩,⟨powerIntervalFromScaled (20444219008711059/25000000000000000:ℚ) (7456804740660,7459947557904), powerIntervalFromScaled (228576143308803127/250000000000000000:ℚ) (8774910133244,8776556967083)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27959234316206,28091411062624)⟩,⟨powerIntervalFromScaled (803229624042190071/1000000000000000000:ℚ) (7264207004997,7267541719668), powerIntervalFromScaled (452067272942617129/500000000000000000:ℚ) (8632895562566,8634718045858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941)⟩,⟨powerIntervalFromScaled (452677796947090071/1000000000000000000:ℚ) (3146982503399,3152211212132), powerIntervalFromScaled (270064638908467129/500000000000000000:ℚ) (4071835745151,4077092442880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030)⟩,⟨powerIntervalFromScaled (837003781970590071/1000000000000000000:ℚ) (7714029278334,7716904707703), powerIntervalFromScaled (467566971662917129/500000000000000000:ℚ) (9068035021976,9069308942355)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27959234316206,28091411062624), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586)⟩,⟨powerIntervalFromScaled (825350450722893181/1000000000000000000:ℚ) (7557864882127,7560904140281), powerIntervalFromScaled (927950667118962883/1000000000000000000:ℚ) (8966605198515,8968009718082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941), powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941)⟩,⟨powerIntervalFromScaled (464600569905293181/1000000000000000000:ℚ) (3268616899436,3273869423399), powerIntervalFromScaled (553480845154462883/1000000000000000000:ℚ) (4219487933737,4224719161411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746)⟩,⟨powerIntervalFromScaled (856062333970993181/1000000000000000000:ℚ) (7971582738625,7974178109502), powerIntervalFromScaled (955791290634962883/1000000000000000000:ℚ) (9361712553873,9362599229086)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586), powerIntervalFromScaled (167698627981/102789888000:ℚ) (29068490122612,29211123803504)⟩,⟨powerIntervalFromScaled (847362940274028271/1000000000000000000:ℚ) (7853690966246,7856416035275), powerIntervalFromScaled (237916040428282311/250000000000000000:ℚ) (9302803746163,9303769171670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103)⟩,⟨powerIntervalFromScaled (476274303245228271/1000000000000000000:ℚ) (3389106379534,3394376083274), powerIntervalFromScaled (141646496343257311/250000000000000000:ℚ) (4366012905254,4371211522308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068)⟩,⟨powerIntervalFromScaled (874942956823128271/1000000000000000000:ℚ) (8229338773238,8231641913897), powerIntervalFromScaled (244068755142382311/250000000000000000:ℚ) (9655811358046,9656296991293)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (29068490122612,29211123803504), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783)⟩,⟨powerIntervalFromScaled (869265827844356541/1000000000000000000:ℚ) (8151564308821,8153956862779), powerIntervalFromScaled (487636821588720263/500000000000000000:ℚ) (9641367513596,9641873146077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659)⟩,⟨powerIntervalFromScaled (487697457444756541/1000000000000000000:ℚ) (3508328554137,3513609199987), powerIntervalFromScaled (289721509432520263/500000000000000000:ℚ) (4511282904640,4516442219578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187)⟩,⟨powerIntervalFromScaled (893644218199556541/1000000000000000000:ℚ) (8487174139443,8489173373521), powerIntervalFromScaled (498291784208920263/500000000000000000:ℚ) (9950203054544,9950274380658)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30201143335694,30354656778129)⟩,⟨powerIntervalFromScaled (891057873236498077/1000000000000000000:ℚ) (8451367215837,8453409334587), powerIntervalFromScaled (998777752190653797/1000000000000000000:ℚ) (9982175879754,9982201450891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384)⟩,⟨powerIntervalFromScaled (498868519959098077/1000000000000000000:ℚ) (3626165429086,3631451171097), powerIntervalFromScaled (592050295616153797/1000000000000000000:ℚ) (4655174259660,4660288023836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173)⟩,⟨powerIntervalFromScaled (912164712019398077/1000000000000000000:ℚ) (8744968552080,8746652694920), powerIntervalFromScaled (1016715398295053797/1000000000000000000:ℚ) (10244406400301,10244762118259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30201143335694,30354656778129), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688)⟩,⟨powerIntervalFromScaled (91273786003522663/100000000000000000:ℚ) (8752985055479,8754659223667), powerIntervalFromScaled (511087577815608497/500000000000000000:ℚ) (10324636793507,10325111122274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304)⟩,⟨powerIntervalFromScaled (50978600430592663/100000000000000000:ℚ) (3742503179231,3747788556770), powerIntervalFromScaled (302203097096408497/500000000000000000:ℚ) (4797567186793,4802629587943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793)⟩,⟨powerIntervalFromScaled (93050305754582663/100000000000000000:ℚ) (9002604547900,9003962902764), powerIntervalFromScaled (518334501070858497/500000000000000000:ℚ) (10538570779464,10539365753705)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145)⟩,⟨powerIntervalFromScaled (467152297389406227/500000000000000000:ℚ) (9056306083231,9057595189117), powerIntervalFromScaled (522732272827948209/500000000000000000:ℚ) (10669064621750,10670058260205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304), powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377)⟩,⟨powerIntervalFromScaled (260224224598456227/500000000000000000:ℚ) (3857231945574,3862511876629), powerIntervalFromScaled (308254560389548209/500000000000000000:ℚ) (4938345616008,4943351271521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793), powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306)⟩,⟨powerIntervalFromScaled (474328949263756227/500000000000000000:ℚ) (9259967360900,9260989715088), powerIntervalFromScaled (528221449385998209/500000000000000000:ℚ) (10832647857960,10833893779615)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809)⟩,⟨powerIntervalFromScaled (238939226542954879/250000000000000000:ℚ) (9361221282425,9362108616580), powerIntervalFromScaled (1068644638826848127/1000000000000000000:ℚ) (11015372979789,11016904910091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166)⟩,⟨powerIntervalFromScaled (132713604427604879/250000000000000000:ℚ) (3970245652972,3975515427191), powerIntervalFromScaled (628357508262548127/1000000000000000000:ℚ) (5077397032207,5082340982185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241)⟩,⟨powerIntervalFromScaled (241656975595379879/250000000000000000:ℚ) (9516944807555,9517621428407), powerIntervalFromScaled (1076035632970048127/1000000000000000000:ℚ) (11126520479510,11128228522344)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32239808354455,32413395395315)⟩,⟨powerIntervalFromScaled (995857769860763511/1000000000000000000:ℚ) (9939634091272,9939720509816), powerIntervalFromScaled (1061703685645271391/1000000000000000000:ℚ) (10911312379919,10912680890589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503)⟩,⟨powerIntervalFromScaled (559766622028463511/1000000000000000000:ℚ) (4289571179470,4294787705471), powerIntervalFromScaled (615696148364071391/1000000000000000000:ℚ) (4928849259529,4933858925918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364)⟩,⟨powerIntervalFromScaled (1003175884941163511/1000000000000000000:ℚ) (10046294130867,10046360854975), powerIntervalFromScaled (1067273997450171391/1000000000000000000:ℚ) (10994799437245,10996298945575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32239808354455,32413395395315), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663)⟩,⟨powerIntervalFromScaled (503329499520200849/500000000000000000:ℚ) (10097143666787,10097284034725), powerIntervalFromScaled (1073046260796769141/1000000000000000000:ℚ) (11081523476931,11083160028734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493)⟩,⟨powerIntervalFromScaled (282460035543650849/500000000000000000:ℚ) (4347299650285,4352502830431), powerIntervalFromScaled (621281900879769141/1000000000000000000:ℚ) (4994212365689,4999193896332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158)⟩,⟨powerIntervalFromScaled (506087079457050849/500000000000000000:ℚ) (10177823164526,10178081134106), powerIntervalFromScaled (1076777860146269141/1000000000000000000:ℚ) (11137701579178,11139427427187)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32835541264734,33015108656501)⟩,⟨powerIntervalFromScaled (203486232891637951/200000000000000000:ℚ) (10254913308061,10255284507855), powerIntervalFromScaled (1084360614845188829/1000000000000000000:ℚ) (11252131563326,11254040560165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493), powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477)⟩,⟨powerIntervalFromScaled (114001755884497951/200000000000000000:ℚ) (4404540443232,4409729303611), powerIntervalFromScaled (626802981542788829/1000000000000000000:ℚ) (5059084157419,5064036549714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822)⟩,⟨powerIntervalFromScaled (204225133290257951/200000000000000000:ℚ) (10309199464473,10309650901065), powerIntervalFromScaled (1086235450577288829/1000000000000000000:ℚ) (11280480854474,11282435484974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32835541264734,33015108656501), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (514087063236587231/500000000000000000:ℚ) (10413016731566,10413622758258), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (287516287525687231/500000000000000000:ℚ) (4461281481598,4466455093217), powerIntervalFromScaled (632259204865307491/1000000000000000000:ℚ) (5123451929104,5128374229342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515015124168787231/500000000000000000:ℚ) (10440409873869,10441056939738), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807), powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315)⟩,⟨powerIntervalFromScaled (188067736675510057/500000000000000000:ℚ) (2401862259462,2406786564629), powerIntervalFromScaled (644172470841397333/1000000000000000000:ℚ) (5264879956737,5269732082558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293), powerIntervalFromScaled (649651937/2141456000:ℚ) (733698726099,742502720452)⟩,⟨powerIntervalFromScaled (225562638218660057/500000000000000000:ℚ) (3131250967022,3136476107936), powerIntervalFromScaled (694627080340697333/1000000000000000000:ℚ) (5877068490695,5881555744147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (350683023270,356089335261), powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871)⟩,⟨powerIntervalFromScaled (219594656497710057/500000000000000000:ℚ) (3011137270128,3016331385368), powerIntervalFromScaled (689749806482997333/1000000000000000000:ℚ) (5816971052450,5821498338643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (241776414525058537/500000000000000000:ℚ) (3464921796287,3470199142431), powerIntervalFromScaled (732611605180402759/1000000000000000000:ℚ) (6351690029141,6355830840865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (733698726099,742502720452), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (291952116676058537/500000000000000000:ℚ) (4562037833577,4567181822795), powerIntervalFromScaled (807185250922502759/1000000000000000000:ℚ) (7316449543028,7319732921088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (852225646101,861862354871), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (280778495837358537/500000000000000000:ℚ) (4309599221931,4314811243375), powerIntervalFromScaled (795332558922302759/1000000000000000000:ℚ) (7160262228908,7163697479018)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444)⟩,⟨powerIntervalFromScaled (73211720772961771/125000000000000000:ℚ) (4582447342639,4587584940078), powerIntervalFromScaled (352707464455615701/500000000000000000:ℚ) (6010683250018,6015078351805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479)⟩,⟨powerIntervalFromScaled (87390524885024271/125000000000000000:ℚ) (5932653499163,5937102940526), powerIntervalFromScaled (402727081551815701/500000000000000000:ℚ) (7293572329030,7296878253680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257)⟩,⟨powerIntervalFromScaled (83779367325299271/125000000000000000:ℚ) (5578464929673,5583142215739), powerIntervalFromScaled (391599447453565701/500000000000000000:ℚ) (7001474759007,7005059398375)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819)⟩,⟨powerIntervalFromScaled (123886770205547449/200000000000000000:ℚ) (4972556973271,4977547962348), powerIntervalFromScaled (42459781463792401/62500000000000000:ℚ) (5689555662810,5694164865805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837)⟩,⟨powerIntervalFromScaled (147898664385187449/200000000000000000:ℚ) (6438910013383,6442981508365), powerIntervalFromScaled (49534430904823651/62500000000000000:ℚ) (7123761058427,7127231100553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2071068468327,2086012259257), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377)⟩,⟨powerIntervalFromScaled (141398037954387449/200000000000000000:ℚ) (6030272806094,6034654036795), powerIntervalFromScaled (47734164099117401/62500000000000000:ℚ) (6749262582023,6753073836932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930)⟩,⟨powerIntervalFromScaled (154143704687821751/250000000000000000:ℚ) (4939113287090,4944118617223), powerIntervalFromScaled (21109013371869279/31250000000000000:ℚ) (5642362608781,5647001118371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837), powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508)⟩,⟨powerIntervalFromScaled (185829968673371751/250000000000000000:ℚ) (6487569898445,6491601983588), powerIntervalFromScaled (12427429249645577/15625000000000000:ℚ) (7160563138935,7163998101114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2331406787789,2346959770377), powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624)⟩,⟨powerIntervalFromScaled (176742817295471751/250000000000000000:ℚ) (6030037395389,6034418793323), powerIntervalFromScaled (23841576148938029/31250000000000000:ℚ) (6738743888385,6742564304185)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141)⟩,⟨powerIntervalFromScaled (121959713283978207/200000000000000000:ℚ) (4860131834680,4865169738809), powerIntervalFromScaled (667729506606857037/1000000000000000000:ℚ) (5548072310644,5552767672681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328)⟩,⟨powerIntervalFromScaled (148656729660238207/200000000000000000:ℚ) (6487108690094,6491141151236), powerIntervalFromScaled (794329296749057037/1000000000000000000:ℚ) (7147090598585,7150538434422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2608575199424,2624630587624), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929)⟩,⟨powerIntervalFromScaled (140571163748218207/200000000000000000:ℚ) (5978901555016,5983318965958), powerIntervalFromScaled (758049423525857037/1000000000000000000:ℚ) (6675947286093,6679821901058)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141), powerIntervalFromScaled (33820147243/51394944000:ℚ) (3999251000653,4016022258372)⟩,⟨powerIntervalFromScaled (616136863642233409/1000000000000000000:ℚ) (4933996555216,4939004050852), powerIntervalFromScaled (646150581520951489/1000000000000000000:ℚ) (5288480017775,5293319898753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572)⟩,⟨powerIntervalFromScaled (753011761922233409/1000000000000000000:ℚ) (6611329550296,6615259051460), powerIntervalFromScaled (779540999423951489/1000000000000000000:ℚ) (6953825788807,6957454254462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2902738585478,2919179884929), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3056243112111,3072830733716)⟩,⟨powerIntervalFromScaled (710456016107833409/1000000000000000000:ℚ) (6073443456950,6077793797197), powerIntervalFromScaled (739169923326751489/1000000000000000000:ℚ) (6434802837577,6438877634887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (3999251000653,4016022258372), powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902)⟩,⟨powerIntervalFromScaled (609732439565076779/1000000000000000000:ℚ) (4859363059521,4864401271707), powerIntervalFromScaled (639474948741216351/1000000000000000000:ℚ) (5208968884435,5213849412432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833)⟩,⟨powerIntervalFromScaled (750010049271976779/1000000000000000000:ℚ) (6572920881830,6576882578457), powerIntervalFromScaled (776281743430016351/1000000000000000000:ℚ) (6911455935015,6915122978031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3056243112111,3072830733716), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505)⟩,⟨powerIntervalFromScaled (705267182404776779/1000000000000000000:ℚ) (6008846939260,6013243336621), powerIntervalFromScaled (733775737595416351/1000000000000000000:ℚ) (6366418128875,6370547355614)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079)⟩,⟨powerIntervalFromScaled (292295783565520491/500000000000000000:ℚ) (4569873443095,4575014993853), powerIntervalFromScaled (640650953093927123/1000000000000000000:ℚ) (5222948359565,5227821866546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152)⟩,⟨powerIntervalFromScaled (365856207461870491/500000000000000000:ℚ) (6340321208400,6344470929228), powerIntervalFromScaled (780887843661727123/1000000000000000000:ℚ) (6971358329444,6974970723419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3214055275262,3230756594505), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3542677600221,3559503938347)⟩,⟨powerIntervalFromScaled (341208357002120491/500000000000000000:ℚ) (5726979701414,5731565264728), powerIntervalFromScaled (736186997795927123/1000000000000000000:ℚ) (6396958444613,6401063492971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (621396254123785881/1000000000000000000:ℚ) (4995553325470,5000534265984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (45014370032064127/62500000000000000:ℚ) (6195708222871,6199968698337), powerIntervalFromScaled (768533579459585881/1000000000000000000:ℚ) (6811058538493,6814815500600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3542677600221,3559503938347), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702)⟩,⟨powerIntervalFromScaled (41633854872357877/62500000000000000:ℚ) (5528837904882,5533544583188), powerIntervalFromScaled (719262278315985881/1000000000000000000:ℚ) (6183569546197,6187839099531)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5670808375332,5685515932736)⟩,⟨powerIntervalFromScaled (504222400173931759/1000000000000000000:ℚ) (3683072525473,3688358748349), powerIntervalFromScaled (609964803172829659/1000000000000000000:ℚ) (4862064632721,4867101761583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697)⟩,⟨powerIntervalFromScaled (672161184177831759/1000000000000000000:ℚ) (5601867090312,5606530295977), powerIntervalFromScaled (764054779167929659/1000000000000000000:ℚ) (6753235275454,6757043064362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3888752379224,3905559892702), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4633821524217,4650125712384)⟩,⟨powerIntervalFromScaled (607761422209131759/1000000000000000000:ℚ) (4836466047143,4841513354295), powerIntervalFromScaled (709970295291129659/1000000000000000000:ℚ) (6067387440787,6071742140997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5670808375332,5685515932736), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6516230664244,6528986649039)⟩,⟨powerIntervalFromScaled (44545995469345459/100000000000000000:ℚ) (3074055665641,3079266874130), powerIntervalFromScaled (548739929402174121/1000000000000000000:ℚ) (4166869896949,4172111065677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314)⟩,⟨powerIntervalFromScaled (62750334356595459/100000000000000000:ℚ) (5067332094269,5072280695983), powerIntervalFromScaled (716885465604874121/1000000000000000000:ℚ) (6153785199893,6158076882340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4633821524217,4650125712384), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5450342059266,5465467342086)⟩,⟨powerIntervalFromScaled (55181188538875459/100000000000000000:ℚ) (4200940961563,4206175801401), powerIntervalFromScaled (652438614513674121/1000000000000000000:ℚ) (5363720079025,5368519916043)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6516230664244,6528986649039), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (238033466787912769/500000000000000000:ℚ) (3386954090776,3392223542262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (329229376545012769/500000000000000000:ℚ) (5436067020225,5440826924294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5450342059266,5465467342086), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (12010891549014927/31250000000000000:ℚ) (2478747032766,2483716591511), powerIntervalFromScaled (291327897036812769/500000000000000000:ℚ) (4547816438483,4552964804058)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905)⟩,⟨powerIntervalFromScaled (205859753819/2000000000000:ℚ) (362726109147,364457708214), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (927505853/856582400:ℚ) (11893606790286,11903071750478)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (679349143515385881/1000000000000000000:ℚ) (5689465749831,5694075009197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43987269273913229/125000000000000000:ℚ) (2179472468950,2184245545174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11893606790286,11903071750478), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (592609084025285881/1000000000000000000:ℚ) (4661584721842,4666696306663)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405)⟩,⟨powerIntervalFromScaled (406532782375195661/1000000000000000000:ℚ) (2690181704352,2695258348728), powerIntervalFromScaled (645088483472902759/1000000000000000000:ℚ) (5275804416905,5280650893425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (649651937/513949440:ℚ) (16666236574383,16705333326747)⟩,⟨powerIntervalFromScaled (75321273591995661/1000000000000000000:ℚ) (230007642747,231256882165), powerIntervalFromScaled (295708456207102759/1000000000000000000:ℚ) (1690988642810,1695309576201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (927505853/685265920:ℚ) (19345386225788,19404031902045)⟩,⟨powerIntervalFromScaled (320424067091595661/1000000000000000000:ℚ) (1901049985274,1905587258197), powerIntervalFromScaled (565578313736902759/1000000000000000000:ℚ) (4354690684958,4359892076643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405), powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128)⟩,⟨powerIntervalFromScaled (240489689528908537/500000000000000000:ℚ) (3438055678200,3443330591410), powerIntervalFromScaled (73816031326613311/100000000000000000:ℚ) (6421986051199,6426071129508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16666236574383,16705333326747), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484)⟩,⟨powerIntervalFromScaled (67081898484858537/500000000000000000:ℚ) (533910013141,536161115040), powerIntervalFromScaled (37281504420173311/100000000000000000:ℚ) (2370995785017,2375900933957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19345386225788,19404031902045), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556)⟩,⟨powerIntervalFromScaled (201039381055108537/500000000000000000:ℚ) (2647295857915,2652352775314), powerIntervalFromScaled (66688956150893311/100000000000000000:ℚ) (5537894889985,5542596251695)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741)⟩,⟨powerIntervalFromScaled (600033592587159881/1000000000000000000:ℚ) (4747021915987,4752103253448), powerIntervalFromScaled (740715582784097333/1000000000000000000:ℚ) (6454440218312,6458499192451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18923624794381,18979072753434)⟩,⟨powerIntervalFromScaled (237506005410459881/1000000000000000000:ℚ) (1228250062976,1231954028199), powerIntervalFromScaled (367345384153397333/1000000000000000000:ℚ) (2320424899218,2325297411665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21072209936628,21144381842556), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21965656661918,22045087396684)⟩,⟨powerIntervalFromScaled (529335815614959881/1000000000000000000:ℚ) (3953689044649,3958960598806), powerIntervalFromScaled (673946848478397333/1000000000000000000:ℚ) (5623588811129,5628238821906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312)⟩,⟨powerIntervalFromScaled (636849051855374001/1000000000000000000:ℚ) (5177796717135,5182692706855), powerIntervalFromScaled (782641588995160869/1000000000000000000:ℚ) (6994208500511,6997799853335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18923624794381,18979072753434), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249)⟩,⟨powerIntervalFromScaled (266426020629074001/1000000000000000000:ℚ) (1452378071553,1456407362131), powerIntervalFromScaled (401218809688860869/1000000000000000000:ℚ) (2639040741133,2644093747224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21965656661918,22045087396684), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621)⟩,⟨powerIntervalFromScaled (570629207382774001/1000000000000000000:ℚ) (4411535470793,4416722507741), powerIntervalFromScaled (720631674726060869/1000000000000000000:ℚ) (6200750264394,6205006959153)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402)⟩,⟨powerIntervalFromScaled (168193798450329767/250000000000000000:ℚ) (5609333230536,5613991914494), powerIntervalFromScaled (205928185492230251/250000000000000000:ℚ) (7535998835898,7539060666014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305)⟩,⟨powerIntervalFromScaled (73607736899954767/250000000000000000:ℚ) (1680342788167,1684651795850), powerIntervalFromScaled (108552532514805251/250000000000000000:ℚ) (2961469528164,2966648818201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22879218804710,22966245581621), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572)⟩,⟨powerIntervalFromScaled (152821522514804767/250000000000000000:ℚ) (4877435534059,4882466458257), powerIntervalFromScaled (191679965396480251/250000000000000000:ℚ) (6787623974036,6791401620400)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730)⟩,⟨powerIntervalFromScaled (367407750395686927/500000000000000000:ℚ) (6379581828541,6383700659463), powerIntervalFromScaled (818210210102642107/1000000000000000000:ℚ) (7462677306888,7465814159864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20923851833256,20994835163545)⟩,⟨powerIntervalFromScaled (174262322644586927/500000000000000000:ℚ) (2149061569725,2153811502430), powerIntervalFromScaled (424657583684142107/1000000000000000000:ℚ) (2866913035082,2872060776854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23812964162243,23907929167572), powerIntervalFromScaled (102953149683/68526592000:ℚ) (24287426452812,24386490429338)⟩,⟨powerIntervalFromScaled (339155630768736927/500000000000000000:ℚ) (5676790842134,5681408027621), powerIntervalFromScaled (763823110263442107/1000000000000000000:ℚ) (6750248548302,6754058943311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262)⟩,⟨powerIntervalFromScaled (376327150222360057/500000000000000000:ℚ) (6606751931471,6610685286592), powerIntervalFromScaled (837525479838306491/1000000000000000000:ℚ) (7721043922165,7723911885504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20923851833256,20994835163545), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082)⟩,⟨powerIntervalFromScaled (181190365904060057/500000000000000000:ℚ) (2274821124714,2279662849183), powerIntervalFromScaled (439916169920306491/1000000000000000000:ℚ) (3018409425033,3023605611695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (24287426452812,24386490429338), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136)⟩,⟨powerIntervalFromScaled (349369096881860057/500000000000000000:ℚ) (5927875967698,5932328688465), powerIntervalFromScaled (785809230725706491/1000000000000000000:ℚ) (7035540366045,7039093387381)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414)⟩,⟨powerIntervalFromScaled (770263687964875209/1000000000000000000:ℚ) (6833436463871,6837173566375), powerIntervalFromScaled (856615588602901391/1000000000000000000:ℚ) (7979098954013,7981685970762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21754472100799,21832171634711)⟩,⟨powerIntervalFromScaled (376001193429075209/1000000000000000000:ℚ) (2400611568686,2405535108783), powerIntervalFromScaled (454942972632601391/1000000000000000000:ℚ) (3169979724209,3175213445491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24766959509832,24870209841136), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25251571526049,25359096200288)⟩,⟨powerIntervalFromScaled (718999726323075209/1000000000000000000:ℚ) (6180277229938,6184549239527), powerIntervalFromScaled (807635429190301391/1000000000000000000:ℚ) (7322402570138,7325680064367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192)⟩,⟨powerIntervalFromScaled (393820912355767077/500000000000000000:ℚ) (7059487269071,7063017922359), powerIntervalFromScaled (87547853044698169/100000000000000000:ℚ) (8236687903927,8238982540997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21754472100799,21832171634711), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647)⟩,⟨powerIntervalFromScaled (194692117652617077/500000000000000000:ℚ) (2526262828188,2531258634187), powerIntervalFromScaled (46973603159248169/100000000000000000:ℚ) (3321453133468,3326713962662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25251571526049,25359096200288), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717)⟩,⟨powerIntervalFromScaled (369547088915117077/500000000000000000:ℚ) (6433840985709,6437916555841), powerIntervalFromScaled (82929986689948169/100000000000000000:ℚ) (7610677807960,7613662174429)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890)⟩,⟨powerIntervalFromScaled (201196727271026909/250000000000000000:ℚ) (7284760242552,7288074824490), powerIntervalFromScaled (894112340143935531/1000000000000000000:ℚ) (8493660188967,8495651631731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399)⟩,⟨powerIntervalFromScaled (100632024737426909/250000000000000000:ℚ) (2651612492423,2656671440329), powerIntervalFromScaled (484293426594835531/1000000000000000000:ℚ) (3472665609917,3477943601681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25741270634444,25853158240717), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26236064909191,26352404633962)⟩,⟨powerIntervalFromScaled (189754975608076909/250000000000000000:ℚ) (6688418237239,6692282155827), powerIntervalFromScaled (850800744251135531/1000000000000000000:ℚ) (7900213109523,7902887298501)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774)⟩,⟨powerIntervalFromScaled (51356073443035683/62500000000000000:ℚ) (7509115140474,7512204597432), powerIntervalFromScaled (912515091594590491/1000000000000000000:ℚ) (8749868964708,8751547011389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616)⟩,⟨powerIntervalFromScaled (25964441301191933/62500000000000000:ℚ) (2776505190243,2781618579997), powerIntervalFromScaled (498613275878790491/1000000000000000000:ℚ) (3623459372671,3628745060034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26236064909191,26352404633962), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165)⟩,⟨powerIntervalFromScaled (48673455525341933/62500000000000000:ℚ) (6943864340223,6947501909070), powerIntervalFromScaled (872136299233690491/1000000000000000000:ℚ) (8190859626751,8193207137293)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263)⟩,⟨powerIntervalFromScaled (106707432054207947/125000000000000000:ℚ) (7938964417074,7941595924688), powerIntervalFromScaled (453322689587389859/500000000000000000:ℚ) (8667889138213,8669668648979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23250273155513,23340433731978)⟩,⟨powerIntervalFromScaled (55422499553070447/125000000000000000:ℚ) (3053140439361,3058346172862), powerIntervalFromScaled (245349846623139859/500000000000000000:ℚ) (3539876948979,3545159508572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26735962366593,26856843990165), powerIntervalFromScaled (216108863749/137053184000:ℚ) (26987827278284,27111013703494)⟩,⟨powerIntervalFromScaled (101705915284870447/125000000000000000:ℚ) (7402047835098,7405245944271), powerIntervalFromScaled (433878845198939859/500000000000000000:ℚ) (8130942488603,8133358572311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757)⟩,⟨powerIntervalFromScaled (431039110657047933/500000000000000000:ℚ) (8053430731460,8055934584572), powerIntervalFromScaled (915528611056110239/1000000000000000000:ℚ) (8792051701360,8793677109797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23250273155513,23340433731978), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918)⟩,⟨powerIntervalFromScaled (224894917861697933/500000000000000000:ℚ) (3117738929868,3122960915730), powerIntervalFromScaled (497537449372210239/1000000000000000000:ℚ) (3612060618998,3617346044283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (216108863749/137053184000:ℚ) (26987827278284,27111013703494), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032)⟩,⟨powerIntervalFromScaled (411772624000247933/500000000000000000:ℚ) (7533763645198,7536827777543), powerIntervalFromScaled (878148520683610239/1000000000000000000:ℚ) (8273356215996,8275608284251)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766)⟩,⟨powerIntervalFromScaled (5440234397823313/6250000000000000:ℚ) (8167596786707,8169970995702), powerIntervalFromScaled (231088207208553127/250000000000000000:ℚ) (8915937779699,8917406922603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23687547133599,23781435910517)⟩,⟨powerIntervalFromScaled (2850866859178313/6250000000000000:ℚ) (3182140548076,3187376823003), powerIntervalFromScaled (126078647802328127/250000000000000000:ℚ) (3684054874152,3689341094187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27240970965992,27366484859032), powerIntervalFromScaled (43592775091/27410636800:ℚ) (27495394415880,27623258516205)⟩,⟨powerIntervalFromScaled (10173338696099/12207031250000:ℚ) (7665627101220,7668553797575), powerIntervalFromScaled (222124212944528127/250000000000000000:ℚ) (8415957831820,8418042145157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046)⟩,⟨powerIntervalFromScaled (21968427346148559/25000000000000000:ℚ) (8281446272972,8283688917931), powerIntervalFromScaled (466558903342917961/500000000000000000:ℚ) (9039530414553,9040841202102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23687547133599,23781435910517), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703)⟩,⟨powerIntervalFromScaled (11560659427728559/25000000000000000:ℚ) (3246328125593,3251576779303), powerIntervalFromScaled (255515449125767961/500000000000000000:ℚ) (3755842088544,3761127089373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43592775091/27410636800:ℚ) (27495394415880,27623258516205), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776)⟩,⟨powerIntervalFromScaled (21080277633431059/25000000000000000:ℚ) (7797621517559,7800407382780), powerIntervalFromScaled (449401238929417961/500000000000000000:ℚ) (8558730174987,8560643060762)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618)⟩,⟨powerIntervalFromScaled (88697678424665571/100000000000000000:ℚ) (8394963083802,8397072314090), powerIntervalFromScaled (470911660442317129/500000000000000000:ℚ) (9162812848271,9163963263629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703), powerIntervalFromScaled (51322503023/34263296000:ℚ) (24129234604992,24226927124279)⟩,⟨powerIntervalFromScaled (46865267200725571/100000000000000000:ℚ) (3310284819230,3315543994156), powerIntervalFromScaled (258843076025367129/500000000000000000:ℚ) (3827404947225,3832686771562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27751098610664,27881335730776), powerIntervalFromScaled (219818887161/137053184000:ℚ) (28008084529635,28140717554875)⟩,⟨powerIntervalFromScaled (85297865703075571/100000000000000000:ℚ) (7929730424203,7932372126969), powerIntervalFromScaled (454532597555167129/500000000000000000:ℚ) (8701656295360,8703394147565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788)⟩,⟨powerIntervalFromScaled (895156369119590071/1000000000000000000:ℚ) (8508131312197,8510105346047), powerIntervalFromScaled (118808643720419777/125000000000000000:ℚ) (9285768520423,9286756619346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (24129234604992,24226927124279), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941)⟩,⟨powerIntervalFromScaled (474817381403390071/1000000000000000000:ℚ) (3373994100889,3379261991859), powerIntervalFromScaled (65535017022332277/125000000000000000:ℚ) (3898726436973,3904003183881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (28008084529635,28140717554875), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030)⟩,⟨powerIntervalFromScaled (862702373867690071/1000000000000000000:ℚ) (8061937561075,8064431833679), powerIntervalFromScaled (114910600210944777/125000000000000000:ℚ) (8844719448361,8846278727439)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167)⟩,⟨powerIntervalFromScaled (451637822305768967/500000000000000000:ℚ) (8620935246826,8622772370921), powerIntervalFromScaled (959055073677062883/1000000000000000000:ℚ) (9408381064148,9409204974578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24575342307382,24676914607308)⟩,⟨powerIntervalFromScaled (240460153191168967/500000000000000000:ℚ) (3437439748024,3442714601931), powerIntervalFromScaled (530812636191162883/1000000000000000000:ℚ) (3969789837611,3975059662161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28266353148687,28401405037030), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28525905440344,28663399222187)⟩,⟨powerIntervalFromScaled (436191035224018967/500000000000000000:ℚ) (8194226872630,8196570510771), powerIntervalFromScaled (929461097679062883/1000000000000000000:ℚ) (8987903089816,8989280322464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691)⟩,⟨powerIntervalFromScaled (911334408717393181/1000000000000000000:ℚ) (8733359368405,8735057937455), powerIntervalFromScaled (483790437483665059/500000000000000000:ℚ) (9530634302649,9531292224312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24575342307382,24676914607308), powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941)⟩,⟨powerIntervalFromScaled (486961249840493181/1000000000000000000:ℚ) (3500605834658,3505885950116), powerIntervalFromScaled (268641719796165059/500000000000000000:ℚ) (4040578713782,4045839826709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28525905440344,28663399222187), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746)⟩,⟨powerIntervalFromScaled (882017563136693181/1000000000000000000:ℚ) (8326582502690,8328772365259), powerIntervalFromScaled (469796942536415059/500000000000000000:ℚ) (9131190871032,9132382650004)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636)⟩,⟨powerIntervalFromScaled (919332461246918233/1000000000000000000:ℚ) (8845388346203,8846946782519), powerIntervalFromScaled (244011584481582311/250000000000000000:ℚ) (9652512245808,9653002449803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941), powerIntervalFromScaled (156566116817/102789888000:ℚ) (25025876931997,25131405544367)⟩,⟨powerIntervalFromScaled (492940016453318233/1000000000000000000:ℚ) (3563476722901,3568760449888), powerIntervalFromScaled (135923083949857311/250000000000000000:ℚ) (4111076907181,4116327574518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28786742373785,28926701151746), powerIntervalFromScaled (223528910573/137053184000:ℚ) (29048864914870,29191311863580)⟩,⟨powerIntervalFromScaled (891608670031218233/1000000000000000000:ℚ) (8458988789508,8461021798368), powerIntervalFromScaled (237420741930182311/250000000000000000:ℚ) (9274566634065,9275569617971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640)⟩,⟨powerIntervalFromScaled (927269603794128271/1000000000000000000:ℚ) (8957007034714,8958423827772), powerIntervalFromScaled (39378049950530771/40000000000000000:ℚ) (9773999086958,9774319915340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (25025876931997,25131405544367), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103)⟩,⟨powerIntervalFromScaled (498856412644328271/1000000000000000000:ℚ) (3626037054943,3631322794428), powerIntervalFromScaled (22001564644382771/40000000000000000:ℚ) (4181268529203,4186507071913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (29048864914870,29191311863580), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068)⟩,⟨powerIntervalFromScaled (901155210931628271/1000000000000000000:ℚ) (8591430261050,8593303400813), powerIntervalFromScaled (38389126052242771/40000000000000000:ℚ) (9418014407215,9418825320312)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720)⟩,⟨powerIntervalFromScaled (18702912794104743/20000000000000000:ℚ) (9068200470420,9069474176436), powerIntervalFromScaled (496397697785570263/500000000000000000:ℚ) (9895079199763,9895229065130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25480845124305,25590407071680)⟩,⟨powerIntervalFromScaled (10094204931096743/20000000000000000:ℚ) (3688271745485,3693557949053), powerIntervalFromScaled (278161786833570263/500000000000000000:ℚ) (4251137953982,4256362747576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29312274026164,29457232392068), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29576970666961,29724463768116)⟩,⟨powerIntervalFromScaled (18213140146192743/20000000000000000:ℚ) (8723891630468,8725601948268), powerIntervalFromScaled (484864621655370263/500000000000000000:ℚ) (9561518400694,9562134032676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292)⟩,⟨powerIntervalFromScaled (942960374049356541/1000000000000000000:ℚ) (9178953868718,9180083110203), powerIntervalFromScaled (250269642073580017/250000000000000000:ℚ) (10015714520291,10015737135230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25480845124305,25590407071680), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659)⟩,⟨powerIntervalFromScaled (510501328013656541/1000000000000000000:ℚ) (3750165974578,3755451144036), powerIntervalFromScaled (140636375857755017/250000000000000000:ℚ) (4320669811789,4325879285936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29576970666961,29724463768116), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187)⟩,⟨powerIntervalFromScaled (920113882279256541/1000000000000000000:ℚ) (8856357791770,8857902397033), powerIntervalFromScaled (244921513245955017/250000000000000000:ℚ) (9705063002481,9705480208264)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186)⟩,⟨powerIntervalFromScaled (950713613589022763/1000000000000000000:ℚ) (9289252620941,9290236086264), powerIntervalFromScaled (1009300558696353797/1000000000000000000:ℚ) (10135761075969,10135957618798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25940253484702,26053926277661)⟩,⟨powerIntervalFromScaled (516229468508722763/1000000000000000000:ℚ) (3811705180843,3816987867824), powerIntervalFromScaled (568704702143853797/1000000000000000000:ℚ) (4389848982769,4395041620897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29842955793313,29993007019187), powerIntervalFromScaled (45447786797/27410636800:ℚ) (30110230358048,30262863169323)⟩,⟨powerIntervalFromScaled (929525660569022763/1000000000000000000:ℚ) (8988813815682,8990189879890), powerIntervalFromScaled (989598391310053797/1000000000000000000:ℚ) (9848632774338,9848848473839)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666)⟩,⟨powerIntervalFromScaled (958405166750998077/1000000000000000000:ℚ) (9399082291493,9399918734437), powerIntervalFromScaled (127182645041269447/125000000000000000:ℚ) (10255353698559,10255725547603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25940253484702,26053926277661), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384)⟩,⟨powerIntervalFromScaled (521894481158298077/1000000000000000000:ℚ) (3872875055051,3878153860602), powerIntervalFromScaled (71850121037744447/125000000000000000:ℚ) (4458660591010,4463834929898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (30110230358048,30262863169323), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173)⟩,⟨powerIntervalFromScaled (938892168492898077/1000000000000000000:ℚ) (9121244945655,9122449702109), powerIntervalFromScaled (124933258872606947/125000000000000000:ℚ) (9992212448001,9992223625919)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447)⟩,⟨powerIntervalFromScaled (966034843599589053/1000000000000000000:ℚ) (9508428615114,9509116854427), powerIntervalFromScaled (512780084253558497/500000000000000000:ℚ) (10374477523023,10375025987774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26404108569189,26521970203626)⟩,⟨powerIntervalFromScaled (527496180684389053/1000000000000000000:ℚ) (3933661534042,3938935108206), powerIntervalFromScaled (290417051062508497/500000000000000000:ℚ) (4527089998893,4532244628255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30378795310800,30534033239173), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30648651598029,30806518246018)⟩,⟨powerIntervalFromScaled (948213233924289053/1000000000000000000:ℚ) (9253636594063,9254667337640), powerIntervalFromScaled (504644453182108497/500000000000000000:ℚ) (10135590627098,10135786921517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712)⟩,⟨powerIntervalFromScaled (97360245580802663/100000000000000000:ℚ) (9617277494211,9617816413160), powerIntervalFromScaled (51679869013395433/50000000000000000:ℚ) (10493117850318,10493844171867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26404108569189,26521970203626), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304)⟩,⟨powerIntervalFromScaled (53303438338472663/100000000000000000:ℚ) (3994050794936,3999317836329), powerIntervalFromScaled (29340195276355433/50000000000000000:ℚ) (4595122801728,4600256363790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30648651598029,30806518246018), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793)⟩,⟨powerIntervalFromScaled (95748868626872663/100000000000000000:ℚ) (9385974338534,9386828425446), powerIntervalFromScaled (50953335673800433/50000000000000000:ℚ) (10278934602531,10279341255704)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131)⟩,⟨powerIntervalFromScaled (245276954158249851/250000000000000000:ℚ) (9725614996324,9726003542237), powerIntervalFromScaled (520786297177248209/500000000000000000:ℚ) (10611260144916,10612165496395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26872416890025,26994545844480)⟩,⟨powerIntervalFromScaled (134627226776899851/250000000000000000:ℚ) (4054029249669,4059288505042), powerIntervalFromScaled (296355091044698209/500000000000000000:ℚ) (4662744822666,4667856011737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30919800163044,31080319203793), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116)⟩,⟨powerIntervalFromScaled (241679589109549851/250000000000000000:ℚ) (9518243918434,9518918765975), powerIntervalFromScaled (514399654976498209/500000000000000000:ℚ) (10422240836546,10422860670802)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876)⟩,⟨powerIntervalFromScaled (494275370444106227/500000000000000000:ℚ) (9833427351659,9833664535474), powerIntervalFromScaled (131185701397691503/125000000000000000:ℚ) (10728890032402,10729975519423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26872416890025,26994545844480), powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377)⟩,⟨powerIntervalFromScaled (271959785612806227/500000000000000000:ℚ) (4113583539773,4118833803575), powerIntervalFromScaled (74819092128954003/125000000000000000:ℚ) (4729942107842,4735029669875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31192241946029,31355437123116), powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306)⟩,⟨powerIntervalFromScaled (487951038413006227/500000000000000000:ℚ) (9650431231488,9650924317788), powerIntervalFromScaled (129810814378066503/125000000000000000:ℚ) (10565494769385,10566330543197)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638)⟩,⟨powerIntervalFromScaled (995931044919386627/1000000000000000000:ℚ) (9940700950728,9940785846533), powerIntervalFromScaled (1057336232809748127/1000000000000000000:ℚ) (10845993297176,10847259958278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402)⟩,⟨powerIntervalFromScaled (549266196611286627/1000000000000000000:ℚ) (4172700531436,4177940645367), powerIntervalFromScaled (604331377186148127/1000000000000000000:ℚ) (4796700921762,4801763653911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31465977884064,31631873011306), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414)⟩,⟨powerIntervalFromScaled (985039681282386627/1000000000000000000:ℚ) (9782522330541,9782831194313), powerIntervalFromScaled (1048128149487348127/1000000000000000000:ℚ) (10708681994091,10709736402312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646)⟩,⟨powerIntervalFromScaled (250812136644829879/250000000000000000:ℚ) (10047354086629,10047422342063), powerIntervalFromScaled (1065124262918763867/1000000000000000000:ℚ) (10962555880220,10964004687312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166)⟩,⟨powerIntervalFromScaled (138637151403104879/250000000000000000:ℚ) (4231367310797,4236596163349), powerIntervalFromScaled (610045910970763867/1000000000000000000:ℚ) (4863007742903,4868044493073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31741008911149,31909627872414), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241)⟩,⟨powerIntervalFromScaled (248532751272504879/250000000000000000:ℚ) (9914503420426,9914625660708), powerIntervalFromScaled (1057724035678263867/1000000000000000000:ℚ) (10851788253477,10853063927582)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32350162579945,32524853606681)⟩,⟨powerIntervalFromScaled (1010503065204063511/1000000000000000000:ℚ) (10153356022347,10153578230011), powerIntervalFromScaled (1072849506781871391/1000000000000000000:ℚ) (11078563876957,11080195735773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503)⟩,⟨powerIntervalFromScaled (559766622028463511/1000000000000000000:ℚ) (4289571179470,4294787705471), powerIntervalFromScaled (615696148364071391/1000000000000000000:ℚ) (4928849259529,4933858925918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32017335958224,32188702707241), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364)⟩,⟨powerIntervalFromScaled (1003175884941163511/1000000000000000000:ℚ) (10046294130867,10046360854975), powerIntervalFromScaled (1067273997450171391/1000000000000000000:ℚ) (10994799437245,10996298945575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32350162579945,32524853606681), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093)⟩,⟨powerIntervalFromScaled (508847210794700849/500000000000000000:ℚ) (10258778573500,10259155472630), powerIntervalFromScaled (1080511771239769141/1000000000000000000:ℚ) (11194003535173,11195819285721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493)⟩,⟨powerIntervalFromScaled (282460035543650849/500000000000000000:ℚ) (4347299650285,4352502830431), powerIntervalFromScaled (621281900879769141/1000000000000000000:ℚ) (4994212365689,4999193896332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32294959953192,32469098513364), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158)⟩,⟨powerIntervalFromScaled (506087079457050849/500000000000000000:ℚ) (10177823164526,10178081134106), powerIntervalFromScaled (1076777860146269141/1000000000000000000:ℚ) (11137701579178,11139427427187)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32872669379842,33052611154819)⟩,⟨powerIntervalFromScaled (204964487593437951/200000000000000000:ℚ) (10363608811080,10364141079623), powerIntervalFromScaled (1088110864676988829/1000000000000000000:ℚ) (11308861253031,11310861670050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493), powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477)⟩,⟨powerIntervalFromScaled (114001755884497951/200000000000000000:ℚ) (4404540443232,4409729303611), powerIntervalFromScaled (626802981542788829/1000000000000000000:ℚ) (5059084157419,5064036549714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32573881820944,32750816285158), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822)⟩,⟨powerIntervalFromScaled (204225133290257951/200000000000000000:ℚ) (10309199464473,10309650901065), powerIntervalFromScaled (1086235450577288829/1000000000000000000:ℚ) (11280480854474,11282435484974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32872669379842,33052611154819), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515943468991987231/500000000000000000:ℚ) (10467833955298,10468522210378), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (287516287525687231/500000000000000000:ℚ) (4461281481598,4466455093217), powerIntervalFromScaled (632259204865307491/1000000000000000000:ℚ) (5123451929104,5128374229342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32854102483378,33033857013822), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515015124168787231/500000000000000000:ℚ) (10440409873869,10441056939738), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T11Pack4Fast.wy smallRowParametersB8T11Pack4Fast.wz smallRowParametersB8T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5916139273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5066323273129/8000000000000:ℚ)):ℝ)*|v|^p+(((397/12500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5981863273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5575391273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-20969/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
