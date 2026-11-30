-- Prove2me | solution 1 for Hlawka310.small_row_band_1_packet_9_10_11_12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:53:41.528892+00:00
-- url     : https://prove2.me/submissions/3ebda50c-79a3-43de-81e2-91344a702f6d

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

def smallRowParametersB1T9Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7903930273129/8000000000000:ℚ),(3343114273129/8000000000000:ℚ),(1209/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (31885837/160609200:ℚ) (324634067974,329925451648)⟩,⟨powerIntervalFromScaled (16231703398587231/500000000000000000:ℚ) (63957821776,64449788531), powerIntervalFromScaled (707413888178343423/1000000000000000000:ℚ) (6003836182411,6008483791125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (3978399/2141456000:ℚ) (16228494,17281774)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (559486661446843423/1000000000000000000:ℚ) (4248726806562,4254246321047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1038068842458,1049220092210), powerIntervalFromScaled (44982853/535364000:ℚ) (52447332554,53762496437)⟩,⟨powerIntervalFromScaled (2622366627587231/500000000000000000:ℚ) (4355355374,4406778661), powerIntervalFromScaled (619810808396643423/1000000000000000000:ℚ) (4940873830141,4946160172398)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (324634067974,329925451648), powerIntervalFromScaled (12240313/200761500:ℚ) (26572819285,27326657473)⟩,⟨powerIntervalFromScaled (510390675998737463/1000000000000000000:ℚ) (3710803928827,3716387594587), powerIntervalFromScaled (901260942231642591/1000000000000000000:ℚ) (8579316845545,8581310973432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (16228494,17281774), powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112)⟩,⟨powerIntervalFromScaled (466984997634837463/1000000000000000000:ℚ) (3255175879651,3260721777620), powerIntervalFromScaled (868266774217442591/1000000000000000000:ℚ) (8120426898142,8122991599765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (52447332554,53762496437), powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437)⟩,⟨powerIntervalFromScaled (487695764702337463/1000000000000000000:ℚ) (3470182329957,3475757337427), powerIntervalFromScaled (873644646710542591/1000000000000000000:ℚ) (8194669021046,8197144018593)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (26572819285,27326657473), powerIntervalFromScaled (306312941/1606092000:ℚ) (298151668207,303133053599)⟩,⟨powerIntervalFromScaled (836150671761690937/1000000000000000000:ℚ) (7681615640216,7684689218093), powerIntervalFromScaled (492029846874960959/500000000000000000:ℚ) (9765940438761,9766291259150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444)⟩,⟨powerIntervalFromScaled (758526319077190937/1000000000000000000:ℚ) (6654029295438,6658141774422), powerIntervalFromScaled (470623195210960959/500000000000000000:ℚ) (9146194737705,9147432872906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437), powerIntervalFromScaled (5106487/16730125:ℚ) (807980454307,817625870509)⟩,⟨powerIntervalFromScaled (784701390070690937/1000000000000000000:ℚ) (6995218820347,6999011328401), powerIntervalFromScaled (480864036589110959/500000000000000000:ℚ) (9441047985881,9441871644901)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (298151668207,303133053599), powerIntervalFromScaled (1433642201/6424368000:ℚ) (415962305402,422248264161)⟩,⟨powerIntervalFromScaled (188620528278052283/200000000000000000:ℚ) (9172793081015,9173994410809), powerIntervalFromScaled (19612974927597429/20000000000000000:ℚ) (9716087760240,9716512211726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482)⟩,⟨powerIntervalFromScaled (171528202491632283/200000000000000000:ℚ) (7974377527403,7977115685194), powerIntervalFromScaled (18073181766357429/20000000000000000:ℚ) (8612985778417,8614936554159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (807980454307,817625870509), powerIntervalFromScaled (144618763/428291200:ℚ) (1000896663690,1011822625965)⟩,⟨powerIntervalFromScaled (176829041041972283/200000000000000000:ℚ) (8340254991594,8342551133224), powerIntervalFromScaled (18593317355397429/20000000000000000:ℚ) (8980818758499,8982283090213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (415962305402,422248264161), powerIntervalFromScaled (821016319/3212184000:ℚ) (554637098081,562255097063)⟩,⟨powerIntervalFromScaled (47648995415362179/50000000000000000:ℚ) (9314741933481,9315744874789), powerIntervalFromScaled (61894652734958089/62500000000000000:ℚ) (9857569539358,9857784022202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486)⟩,⟨powerIntervalFromScaled (43000904613247179/50000000000000000:ℚ) (8006976052853,8009675843558), powerIntervalFromScaled (56591479272020589/62500000000000000:ℚ) (8638349243519,8640267229539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (1000896663690,1011822625965), powerIntervalFromScaled (396278647/1070728000:ℚ) (1215742516177,1227886967012)⟩,⟨powerIntervalFromScaled (44320836065617179/50000000000000000:ℚ) (8371856927542,8374113734567), powerIntervalFromScaled (58238812995658089/62500000000000000:ℚ) (9011521765356,9012944448544)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (554637098081,562255097063), powerIntervalFromScaled (74016923/256974720:ℚ) (714519565806,723468654622)⟩,⟨powerIntervalFromScaled (958443246553423191/1000000000000000000:ℚ) (9393557519045,9394448889428), powerIntervalFromScaled (995619741771689277/1000000000000000000:ℚ) (9935504965508,9935602470396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075)⟩,⟨powerIntervalFromScaled (858335558508123191/1000000000000000000:ℚ) (7983897891412,7986624864971), powerIntervalFromScaled (903235277057789277/1000000000000000000:ℚ) (8607032567606,8608991023238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1215742516177,1227886967012), powerIntervalFromScaled (862020773/2141456000:ℚ) (1452761029616,1466040930602)⟩,⟨powerIntervalFromScaled (884186018955423191/1000000000000000000:ℚ) (8340822464159,8343117901059), powerIntervalFromScaled (929509199962089277/1000000000000000000:ℚ) (8978588118929,8980055470310)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (714519565806,723468654622), powerIntervalFromScaled (3909236587/12848736000:ℚ) (802510796037,812116937298)⟩,⟨powerIntervalFromScaled (968893805502358883/1000000000000000000:ℚ) (9544913541705,9545587851935), powerIntervalFromScaled (123546746759820921/125000000000000000:ℚ) (9829113152151,9829370114718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1832819996962,1847547719886)⟩,⟨powerIntervalFromScaled (865350727243558883/1000000000000000000:ℚ) (8080261492703,8082874296703), powerIntervalFromScaled (111100243760570921/125000000000000000:ℚ) (8405082199040,8407297456057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1452761029616,1466040930602), powerIntervalFromScaled (71740201/171316480:ℚ) (1579655947382,1593466261110)⟩,⟨powerIntervalFromScaled (890758873121158883/1000000000000000000:ℚ) (8432372925044,8434553904666), powerIntervalFromScaled (114318728462195921/125000000000000000:ℚ) (8766419328190,8768170029976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (802510796037,812116937298), powerIntervalFromScaled (257351689/803046000:ℚ) (895916616090,906170094171)⟩,⟨powerIntervalFromScaled (121037909769450513/125000000000000000:ℚ) (9536340182266,9537026885243), powerIntervalFromScaled (39510391262613879/40000000000000000:ℚ) (9820111721876,9820382095828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1832819996962,1847547719886), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785)⟩,⟨powerIntervalFromScaled (107677342874275513/125000000000000000:ℚ) (8026204147672,8028881213396), powerIntervalFromScaled (35389154458913879/40000000000000000:ℚ) (8348371303722,8350657360345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71740201/171316480:ℚ) (1579655947382,1593466261110), powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148)⟩,⟨powerIntervalFromScaled (110783913157238013/125000000000000000:ℚ) (8369832709625,8372092041598), powerIntervalFromScaled (36401810657233879/40000000000000000:ℚ) (8702851456478,8704685547008)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (895916616090,906170094171), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1099106002879,1110613576247)⟩,⟨powerIntervalFromScaled (38244656552464441/40000000000000000:ℚ) (9359963901462,9360902949754), powerIntervalFromScaled (496566409199960369/500000000000000000:ℚ) (9898947209482,9899099701830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2227574618098,2243409339975)⟩,⟨powerIntervalFromScaled (33713473497552441/40000000000000000:ℚ) (7772323329435,7775294760502), powerIntervalFromScaled (443367678865210369/500000000000000000:ℚ) (8376292954665,8378544225734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1994200207799,2009424692590)⟩,⟨powerIntervalFromScaled (34649412087092441/40000000000000000:ℚ) (8092438792073,8095037044332), powerIntervalFromScaled (455753384573660369/500000000000000000:ℚ) (8723459716912,8725266850191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1099106002879,1110613576247), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1324341679719,1337031245691)⟩,⟨powerIntervalFromScaled (9483327382508507/10000000000000000:ℚ) (9247868902504,9248965717175), powerIntervalFromScaled (492674495349634951/500000000000000000:ℚ) (9784805503484,9785128360044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2227574618098,2243409339975), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969)⟩,⟨powerIntervalFromScaled (8290511884230507/10000000000000000:ℚ) (7585676302588,7588856152392), powerIntervalFromScaled (436251064588684951/500000000000000000:ℚ) (8178878270724,8181372433290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1994200207799,2009424692590), powerIntervalFromScaled (107041121/214145600:ℚ) (2299026437916,2315024281719)⟩,⟨powerIntervalFromScaled (8505334346480507/10000000000000000:ℚ) (7877161953633,7880013328043), powerIntervalFromScaled (447919785103634951/500000000000000000:ℚ) (8503359610593,8505450804759)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1324341679719,1337031245691), powerIntervalFromScaled (144618763/321218400:ℚ) (1841871649662,1856628962456)⟩,⟨powerIntervalFromScaled (454524624028265363/500000000000000000:ℚ) (8688815849850,8690668257770), powerIntervalFromScaled (98152683039023667/100000000000000000:ℚ) (9728913548904,9729319093970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930)⟩,⟨powerIntervalFromScaled (389491053054565363/500000000000000000:ℚ) (6920200941221,6924066008462), powerIntervalFromScaled (86261887750663667/100000000000000000:ℚ) (8042691353682,8045348878205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2299026437916,2315024281719), powerIntervalFromScaled (151167271/267682000:ℚ) (2977815878410,2994880204859)⟩,⟨powerIntervalFromScaled (397612061908115363/500000000000000000:ℚ) (7133919326242,7137574478794), powerIntervalFromScaled (88405835457053667/100000000000000000:ℚ) (8339047465355,8341345106387)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1841871649662,1856628962456), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (471751417517012769/500000000000000000:ℚ) (9178530735876,9179724110872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (406840176119912769/500000000000000000:ℚ) (7379295229270,7382697425610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2977815878410,2994880204859), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (414954206079612769/500000000000000000:ℚ) (7597239859980,7600406997817)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (674132563/803046000:ℚ) (6900655562831,6912741261501)⟩,⟨powerIntervalFromScaled (4364158738499/10000000000000:ℚ) (2946030828579,2951496703650), powerIntervalFromScaled (34924948019339559/40000000000000000:ℚ) (8187467801512,8189951544804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592)⟩,⟨powerIntervalFromScaled (348366930301/1250000000000:ℚ) (1521086386949,1525437148517), powerIntervalFromScaled (29062007141855559/40000000000000000:ℚ) (6244745157750,6249206353623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488)⟩,⟨powerIntervalFromScaled (277902753689/1250000000000:ℚ) (1090174527001,1093845220519), powerIntervalFromScaled (29062007141855559/40000000000000000:ℚ) (6244745157750,6249206353623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6900655562831,6912741261501), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (698850466595309063/1000000000000000000:ℚ) (5897021669574,5901747276280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (540577989147209063/1000000000000000000:ℚ) (4038786959959,4044344576072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (483974695238009063/1000000000000000000:ℚ) (3431227435130,3436798705231)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527434020030442591/1000000000000000000:ℚ) (3894881696674,3900455918925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (613975732201842591/1000000000000000000:ℚ) (4872467303955,4877783599572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (885763070938242591/1000000000000000000:ℚ) (8362759231976,8365027381362)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23138079218890,23230254798588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (582534279034443423/1000000000000000000:ℚ) (4509199414991,4514649866575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801)⟩,⟨powerIntervalFromScaled (8030857672739277/500000000000000000:ℚ) (22670251814,22880597487), powerIntervalFromScaled (630155560755743423/1000000000000000000:ℚ) (5062899705073,5068129063091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714), powerIntervalFromScaled (429021187/267682000:ℚ) (27055383618653,27183307122317)⟩,⟨powerIntervalFromScaled (142800335376489277/500000000000000000:ℚ) (1576976441999,1581400513458), powerIntervalFromScaled (977839511407343423/1000000000000000000:ℚ) (9675091061160,9675575773503)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23138079218890,23230254798588), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25317888655070,25429596209074)⟩,⟨powerIntervalFromScaled (201995509654516383/1000000000000000000:ℚ) (946498171496,949888681811), powerIntervalFromScaled (56560643487598253/100000000000000000:ℚ) (4317402718115,4322906315187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088)⟩,⟨powerIntervalFromScaled (249201830051316383/1000000000000000000:ℚ) (1289901501532,1293914500239), powerIntervalFromScaled (59051286147738253/100000000000000000:ℚ) (4600523540623,4605944306528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27055383618653,27183307122317), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29418126881938,29568952594919)⟩,⟨powerIntervalFromScaled (593725949630816383/1000000000000000000:ℚ) (4637466998973,4642874972114), powerIntervalFromScaled (97954207346048253/100000000000000000:ℚ) (9699930824768,9700379056599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25317888655070,25429596209074), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (138204432753387231/500000000000000000:ℚ) (1502742796761,1507068823077), powerIntervalFromScaled (662251553534164861/1000000000000000000:ℚ) (5447531575872,5452552624852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (150544173719687231/500000000000000000:ℚ) (1704627413421,1709207803207), powerIntervalFromScaled (662251553534164861/1000000000000000000:ℚ) (5447531575872,5452552624852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29418126881938,29568952594919), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (343216344096787231/500000000000000000:ℚ) (5743230277622,5748063021110), powerIntervalFromScaled (1094907939101364861/1000000000000000000:ℚ) (11427518859796,11429835414881)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T9Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T9Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (322836769/535364000:ℚ) (3422218348048,3439571780108)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171978589005512769/500000000000000000:ℚ) (2074140659877,2079095154924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1038068842458,1049220092210), powerIntervalFromScaled (221487453/428291200:ℚ) (2470888528118,2487236333614)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (411081914929843423/1000000000000000000:ℚ) (2697466344751,2702832372396)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3422218348048,3439571780108), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4353432305320,4370543219918)⟩,⟨powerIntervalFromScaled (76069019754237463/1000000000000000000:ℚ) (224375048151,225670951180), powerIntervalFromScaled (92280308950747319/250000000000000000:ℚ) (2301631913103,2306765671953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2198724084239,2214489889592)⟩,⟨powerIntervalFromScaled (291674352786837463/1000000000000000000:ℚ) (1626655231850,1631141936907), powerIntervalFromScaled (141498570719097319/250000000000000000:ℚ) (4321767054984,4327269584248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2470888528118,2487236333614), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3433403797260,3450760833394)⟩,⟨powerIntervalFromScaled (168047258406637463/1000000000000000000:ℚ) (721667792277,724550898487), powerIntervalFromScaled (116063554448997319/250000000000000000:ℚ) (3227158126137,3232698673670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4353432305320,4370543219918), powerIntervalFromScaled (120138137/160609200:ℚ) (5403687247460,5419398669897)⟩,⟨powerIntervalFromScaled (167441752103392207/1000000000000000000:ℚ) (717838387416,720712010765), powerIntervalFromScaled (432925166534842591/1000000000000000000:ℚ) (2911364885803,2916818809133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2198724084239,2214489889592), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (396849139344092207/1000000000000000000:ℚ) (2560946666882,2566243258236), powerIntervalFromScaled (648395988642942591/1000000000000000000:ℚ) (5280379244354,5285496055535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3433403797260,3450760833394), powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657)⟩,⟨powerIntervalFromScaled (251258407727392207/1000000000000000000:ℚ) (1305622337231,1309660181722), powerIntervalFromScaled (524928017340842591/1000000000000000000:ℚ) (3867636123977,3873212591317)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5403687247460,5419398669897), powerIntervalFromScaled (3281307341/4282912000:ℚ) (5685025919178,5700190519240)⟩,⟨powerIntervalFromScaled (296444925197590937/1000000000000000000:ℚ) (1666021196411,1670555893041), powerIntervalFromScaled (361073017052612659/1000000000000000000:ℚ) (2228047448148,2233127128688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3361546461099,3378877323741)⟩,⟨powerIntervalFromScaled (528576244747490937/1000000000000000000:ℚ) (3907320492804,3912893593846), powerIntervalFromScaled (590627224005112659/1000000000000000000:ℚ) (4601836827201,4607257146031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4873682556349,4890233651232)⟩,⟨powerIntervalFromScaled (377440611998390937/1000000000000000000:ℚ) (2378498893192,2383685330719), powerIntervalFromScaled (445010275021012659/1000000000000000000:ℚ) (3031941153864,3037433995949)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (3281307341/4282912000:ℚ) (5685025919178,5700190519240), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5973918624548,5988453520099)⟩,⟨powerIntervalFromScaled (75218907084032683/250000000000000000:ℚ) (1702852622395,1707430940940), powerIntervalFromScaled (363725015338129217/1000000000000000000:ℚ) (2252209556198,2257307394734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3361546461099,3378877323741), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651)⟩,⟨powerIntervalFromScaled (133858889320232683/250000000000000000:ℚ) (3982285805639,3987850884597), powerIntervalFromScaled (596072961146029217/1000000000000000000:ℚ) (4664512454617,4669910779362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4873682556349,4890233651232), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5193787810534,5209862463882)⟩,⟨powerIntervalFromScaled (94683683489457683/250000000000000000:ℚ) (2390528736432,2395723073928), powerIntervalFromScaled (444859351621029217/1000000000000000000:ℚ) (3030425673418,3035918072110)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5973918624548,5988453520099), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6270386589407,6284206913778)⟩,⟨powerIntervalFromScaled (7554609319768281/25000000000000000:ℚ) (1713781358030,1718372386286), powerIntervalFromScaled (181626914698847671/500000000000000000:ℚ) (2247910506027,2253005142692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797)⟩,⟨powerIntervalFromScaled (13471885387220781/25000000000000000:ℚ) (4020052033184,4025612257532), powerIntervalFromScaled (299049762265297671/500000000000000000:ℚ) (4687905916857,4693295704229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5193787810534,5209862463882), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5524669167832,5540153691678)⟩,⟨powerIntervalFromScaled (9414742375018281/25000000000000000:ℚ) (2370599617108,2375780817001), powerIntervalFromScaled (220633455399547671/500000000000000000:ℚ) (2994424602701,2999906128965)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6270386589407,6284206913778), powerIntervalFromScaled (20852199361/25697472000:ℚ) (6421467809846,6434898413234)⟩,⟨powerIntervalFromScaled (315644340356627301/1000000000000000000:ℚ) (1827473509839,1832190602556), powerIntervalFromScaled (173467329312504033/500000000000000000:ℚ) (2100659182231,2105636448666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4041146354520,4058454577262)⟩,⟨powerIntervalFromScaled (553288723953827301/1000000000000000000:ℚ) (4179535679919,4185069528811), powerIntervalFromScaled (291989863824904033/500000000000000000:ℚ) (4525700546325,4531145840018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5524669167832,5540153691678), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5694162717018,5709308441547)⟩,⟨powerIntervalFromScaled (388203337525327301/1000000000000000000:ℚ) (2479137545482,2484387271112), powerIntervalFromScaled (210753200391254033/500000000000000000:ℚ) (2798892684209,2804303479051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (20852199361/25697472000:ℚ) (6421467809846,6434898413234), powerIntervalFromScaled (878544601/1070728000:ℚ) (6574450612168,6587469549761)⟩,⟨powerIntervalFromScaled (313774601979283953/1000000000000000000:ℚ) (1811540376808,1816240465383), powerIntervalFromScaled (172285097346910959/500000000000000000:ℚ) (2079591549357,2084550766878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4041146354520,4058454577262), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591)⟩,⟨powerIntervalFromScaled (552297176696283953/1000000000000000000:ℚ) (4168500407947,4174036383163), powerIntervalFromScaled (291301170113210959/500000000000000000:ℚ) (4509975961486,4515426172389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5694162717018,5709308441547), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5866364370569,5881141561814)⟩,⟨powerIntervalFromScaled (384407400773983953/1000000000000000000:ℚ) (2443490048093,2448718078692), powerIntervalFromScaled (208650351988310959/500000000000000000:ℚ) (2757828036924,2763221390341)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6574450612168,6587469549761), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6729337532339,6741922621039)⟩,⟨powerIntervalFromScaled (62227041140492283/200000000000000000:ℚ) (1789125057266,1793800863115), powerIntervalFromScaled (170717229660934819/500000000000000000:ℚ) (2051757358265,2056692232531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4331540663783,4348668943012)⟩,⟨powerIntervalFromScaled (110092114701032283/200000000000000000:ℚ) (4148085015561,4153624807626), powerIntervalFromScaled (290189117542834819/500000000000000000:ℚ) (4484622227288,4490080191318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5866364370569,5881141561814), powerIntervalFromScaled (5402789353/6852659200:ℚ) (6041278699489,6055657196268)⟩,⟨powerIntervalFromScaled (75952349635912283/200000000000000000:ℚ) (2400089488841,2405290039311), powerIntervalFromScaled (206121541740884819/500000000000000000:ℚ) (2708704404009,2714075673045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6729337532339,6741922621039), powerIntervalFromScaled (431016251/513949440:ℚ) (6886131081796,6898259902275)⟩,⟨powerIntervalFromScaled (76932132453584451/250000000000000000:ℚ) (1760326559545,1764970541102), powerIntervalFromScaled (6750603199333429/20000000000000000:ℚ) (2017270081297,2022173997640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4331540663783,4348668943012), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622)⟩,⟨powerIntervalFromScaled (136945262269909451/250000000000000000:ℚ) (4118357719662,4123902796855), powerIntervalFromScaled (11546196936445429/20000000000000000:ℚ) (4449719605058,4455187886461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (6041278699489,6055657196268), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6218910218981,6232859437544)⟩,⟨powerIntervalFromScaled (93567144071859451/250000000000000000:ℚ) (2349095104491,2354261842964), powerIntervalFromScaled (8126720865033429/20000000000000000:ℚ) (2651691232232,2657035173308)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6886131081796,6898259902275), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7044833747948,7056483646660)⟩,⟨powerIntervalFromScaled (15177852667377179/50000000000000000:ℚ) (1725268121886,1729872394761), powerIntervalFromScaled (20803757634381437/62500000000000000:ℚ) (1976266662511,1981132605599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4632600894238,4649445746477)⟩,⟨powerIntervalFromScaled (27213042168292179/50000000000000000:ℚ) (4079408349805,4084959858842), powerIntervalFromScaled (35837483323168937/62500000000000000:ℚ) (4405369712498,4410850504642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6218910218981,6232859437544), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6399263389888,6412752328449)⟩,⟨powerIntervalFromScaled (18396509258432179/50000000000000000:ℚ) (2290693794957,2295819743974), powerIntervalFromScaled (24973888026975187/62500000000000000:ℚ) (2586984867069,2592295536663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7044833747948,7056483646660), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7205447994659,7216596085818)⟩,⟨powerIntervalFromScaled (298623364304176161/1000000000000000000:ℚ) (1684097702707,1688653961376), powerIntervalFromScaled (20464206219045589/62500000000000000:ℚ) (1928908002082,1933728477146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4632600894238,4649445746477), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587)⟩,⟨powerIntervalFromScaled (539902309627276161/1000000000000000000:ℚ) (4031348507437,4036907174925), powerIntervalFromScaled (35540661554733089/62500000000000000:ℚ) (4351695697396,4357190724425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6399263389888,6412752328449), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6582342620070,6595339863227)⟩,⟨powerIntervalFromScaled (360748986563276161/1000000000000000000:ℚ) (2225100986240,2230178425371), powerIntervalFromScaled (24499020956920589/62500000000000000:ℚ) (2514809360479,2520080017227)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7205447994659,7216596085818), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7367976262726,7378599430242)⟩,⟨powerIntervalFromScaled (292930168991423191/1000000000000000000:ℚ) (1636988645777,1641488087064), powerIntervalFromScaled (321234785239784173/1000000000000000000:ℚ) (1875379596390,1880146552240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4944367696969,4960821883820)⟩,⟨powerIntervalFromScaled (534707923633623191/1000000000000000000:ℚ) (3974311809631,3979877844320), powerIntervalFromScaled (563065236990284173/1000000000000000000:ℚ) (4288842491472,4294352910836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6582342620070,6595339863227), powerIntervalFromScaled (28501138849/34263296000:ℚ) (6768152265731,6780625988785)⟩,⟨powerIntervalFromScaled (352727513137123191/1000000000000000000:ℚ) (2152561704561,2157582074737), powerIntervalFromScaled (383545322698684173/1000000000000000000:ℚ) (2435417466921,2440640475361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7367976262726,7378599430242), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7532420970329,7542495869710)⟩,⟨powerIntervalFromScaled (143240151341208627/500000000000000000:ℚ) (1584140541049,1588573789721), powerIntervalFromScaled (314285825307189277/1000000000000000000:ℚ) (1815892352102,1820597106231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4944367696969,4960821883820), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723)⟩,⟨powerIntervalFromScaled (264340147090558627/500000000000000000:ℚ) (3908454221934,3914027217795), powerIntervalFromScaled (556646681882889277/1000000000000000000:ℚ) (4216977149075,4222503455007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28501138849/34263296000:ℚ) (6768152265731,6780625988785), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6956696632694,6968614605869)⟩,⟨powerIntervalFromScaled (171934214533258627/500000000000000000:ℚ) (2073351893476,2078305703362), powerIntervalFromScaled (374268225006689277/1000000000000000000:ℚ) (2349091854745,2354258591010)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7532420970329,7542495869710), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7867069266436,7875976691771)⟩,⟨powerIntervalFromScaled (262507830055058883/1000000000000000000:ℚ) (1392689285936,1396859619684), powerIntervalFromScaled (12590750565445879/40000000000000000:ℚ) (1820006628188,1824715778482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500)⟩,⟨powerIntervalFromScaled (505321691482158883/1000000000000000000:ℚ) (3656611441303,3662195278420), powerIntervalFromScaled (22303320592805879/40000000000000000:ℚ) (4227436455392,4232960563919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6956696632694,6968614605869), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7342006509249,7352714693532)⟩,⟨powerIntervalFromScaled (314834029878958883/1000000000000000000:ℚ) (1820562872902,1825272616467), powerIntervalFromScaled (14893647915985879/40000000000000000:ℚ) (2331286439085,2336440975478)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7867069266436,7875976691771), powerIntervalFromScaled (397992053/428291200:ℚ) (8559467123808,8565749620633)⟩,⟨powerIntervalFromScaled (8424112374920441/40000000000000000:ℚ) (1006540051791,1010051414332), powerIntervalFromScaled (154276332171784951/500000000000000000:ℚ) (1767279634669,1771931364914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6120427532282,6134617745208)⟩,⟨powerIntervalFromScaled (18148639876620441/40000000000000000:ℚ) (3119769613812,3125286207500), powerIntervalFromScaled (276020847843584951/500000000000000000:ℚ) (4165658591851,4171195107472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7342006509249,7352714693532), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8145627060455,8153511532366)⟩,⟨powerIntervalFromScaled (10073064727988441/40000000000000000:ℚ) (1309976620869,1314021296029), powerIntervalFromScaled (180529470031134951/500000000000000000:ℚ) (2227919417739,2232999001007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8559467123808,8565749620633), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9282788900213,9286048215607)⟩,⟨powerIntervalFromScaled (83053661370715363/500000000000000000:ℚ) (709422220397,712274893175), powerIntervalFromScaled (25801428598133667/100000000000000000:ℚ) (1357694097285,1361812202927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6120427532282,6134617745208), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516)⟩,⟨powerIntervalFromScaled (204135513225265363/500000000000000000:ℚ) (2670324204153,2675677279215), powerIntervalFromScaled (50191824513393667/100000000000000000:ℚ) (3620369354486,3625952627550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8145627060455,8153511532366), powerIntervalFromScaled (814772927/856582400:ℚ) (8993463564507,8997965115351)⟩,⟨powerIntervalFromScaled (97457816383515363/500000000000000000:ℚ) (898009878005,901298580909), powerIntervalFromScaled (29939829231663667/100000000000000000:ℚ) (1690543099378,1695106974831)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9282788900213,9286048215607), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (7848905442579207/250000000000000000:ℚ) (60881419541,61354309602), powerIntervalFromScaled (99705554989462769/500000000000000000:ℚ) (928703335535,932056932371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (221235893535362769/500000000000000000:ℚ) (3006483655163,3011968896049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8993463564507,8997965115351), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (7848905442579207/250000000000000000:ℚ) (60881419541,61354309602), powerIntervalFromScaled (114171821774762769/500000000000000000:ℚ) (1133972795673,1137722988580)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3002886340417/10000000000000:ℚ) (1697958205357,1702530797388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (2594629349/2141456000:ℚ) (14993486066046,15022294858875)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29963158871/80000000000:ℚ) (2351601756465,2356770195951)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16161992620614,16198807021717)⟩,⟨powerIntervalFromScaled (31105687999072283/200000000000000000:ℚ) (643844948469,646529031333), powerIntervalFromScaled (17300462533629879/40000000000000000:ℚ) (2907266174996,2912718643961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969), powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9719505043013879/40000000000000000:ℚ) (1242773018903,1246709775365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (14993486066046,15022294858875), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17350514037973,17395884990599)⟩,⟨powerIntervalFromScaled (45859214882192283/200000000000000000:ℚ) (1140951163114,1144713782624), powerIntervalFromScaled (22088774409157879/40000000000000000:ℚ) (4167634758673,4173170898813)⟩⟩]

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16161992620614,16198807021717), powerIntervalFromScaled (331943657/256974720:ℚ) (17162362961967,17206352751582)⟩,⟨powerIntervalFromScaled (7285608155748281/25000000000000000:ℚ) (1624600415065,1629084575638), powerIntervalFromScaled (225986125418310959/500000000000000000:ℚ) (3102113153599,3107625277121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425)⟩,⟨powerIntervalFromScaled (2579224153955781/25000000000000000:ℚ) (351590226060,353380060001), powerIntervalFromScaled (137575738660460959/500000000000000000:ℚ) (1492677856208,1496990166318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17350514037973,17395884990599), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18597058536621,18651821264648)⟩,⟨powerIntervalFromScaled (10256911699145781/25000000000000000:ℚ) (2689679871633,2695042226046), powerIntervalFromScaled (298259551071610959/500000000000000000:ℚ) (4669659214567,4675055676249)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17162362961967,17206352751582), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17674411568111,17722182919455)⟩,⟨powerIntervalFromScaled (90144319135682683/250000000000000000:ℚ) (2223540107416,2228616356769), powerIntervalFromScaled (449065899201429217/1000000000000000000:ℚ) (3072756339057,3078260692264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425), powerIntervalFromScaled (12838749773/10278988800:ℚ) (15987024517166,16022613784161)⟩,⟨powerIntervalFromScaled (46249100428057683/250000000000000000:ℚ) (831471371824,834613842937), powerIntervalFromScaled (279108985672029217/1000000000000000000:ℚ) (1524429630794,1528784864212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18597058536621,18651821264648), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19237411222770,19297155440210)⟩,⟨powerIntervalFromScaled (126011708502032683/250000000000000000:ℚ) (3643022343896,3648606033654), powerIntervalFromScaled (606563151276929217/1000000000000000000:ℚ) (4786010695218,4791362762185)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17674411568111,17722182919455), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17933407065182,17983118244760)⟩,⟨powerIntervalFromScaled (790902661063571/2000000000000000:ℚ) (2547662389510,2552951643852), powerIntervalFromScaled (444373566274612659/1000000000000000000:ℚ) (3025549368675,3031040332873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (15987024517166,16022613784161), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16281497428834,16319153809636)⟩,⟨powerIntervalFromScaled (453425250874571/2000000000000000:ℚ) (1122054510103,1125783328633), powerIntervalFromScaled (277977122762212659/1000000000000000000:ℚ) (1515326569107,1519669600277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19237411222770,19297155440210), powerIntervalFromScaled (47091039899/34263296000:ℚ) (19561866528283,19624173857910)⟩,⟨powerIntervalFromScaled (1103502591995371/2000000000000000:ℚ) (4162429118332,4167966244506), powerIntervalFromScaled (608479127589612659/1000000000000000000:ℚ) (4808309957013,4813653022577)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17933407065182,17983118244760), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (404424683639790937/1000000000000000000:ℚ) (2633326982909,2638661727328), powerIntervalFromScaled (454381618952073133/1000000000000000000:ℚ) (3126517922976,3132036185075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16281497428834,16319153809636), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (239233720004990937/1000000000000000000:ℚ) (1214578036855,1218467889098), powerIntervalFromScaled (291631514587873133/1000000000000000000:ℚ) (1626303111364,1630789380669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (19561866528283,19624173857910), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (567270629949890937/1000000000000000000:ℚ) (4336139410529,4341638376153), powerIntervalFromScaled (625184374988073133/1000000000000000000:ℚ) (5004140525463,5009397886422)⟩⟩])))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18457347963374,18511037713261)⟩,⟨powerIntervalFromScaled (412998843846769591/1000000000000000000:ℚ) (2716026895069,2721401541202), powerIntervalFromScaled (463992168392942591/1000000000000000000:ℚ) (3224473601483,3230013617042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (131733679919/102789888000:ℚ) (16878932224251,16920860055126)⟩,⟨powerIntervalFromScaled (251440218078769591/1000000000000000000:ℚ) (1307015070534,1311055102235), powerIntervalFromScaled (304974402579442591/1000000000000000000:ℚ) (1737154538130,1741772394186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20219347510149,20286927161099)⟩,⟨powerIntervalFromScaled (582478087304369591/1000000000000000000:ℚ) (4508558325932,4514008976060), powerIntervalFromScaled (641581113176742591/1000000000000000000:ℚ) (5198781972043,5203942632555)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18457347963374,18511037713261), powerIntervalFromScaled (1017399767/755808000:ℚ) (18722296343493,18778025160450)⟩,⟨powerIntervalFromScaled (105292983616612599/250000000000000000:ℚ) (2795619799460,2801029237913), powerIntervalFromScaled (473203091592780727/1000000000000000000:ℚ) (3319263145907,3324819911965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (16878932224251,16920860055126), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327)⟩,⟨powerIntervalFromScaled (65832590138537599/250000000000000000:ℚ) (1399125998034,1403305791728), powerIntervalFromScaled (318003792780480727/1000000000000000000:ℚ) (1847643692860,1852382009298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20219347510149,20286927161099), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20552378112752,20622667512572)⟩,⟨powerIntervalFromScaled (149342972285987599/250000000000000000:ℚ) (4679502190000,4684895064703), powerIntervalFromScaled (657667326804980727/1000000000000000000:ℚ) (5392042568665,5397096281517)⟩⟩])

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18722296343493,18778025160450), powerIntervalFromScaled (34824463141/25697472000:ℚ) (18989231981997,19047033269183)⟩,⟨powerIntervalFromScaled (85788426369588627/200000000000000000:ℚ) (2871971217218,2877410798181), powerIntervalFromScaled (48201232665543941/100000000000000000:ℚ) (3410740943693,3416309979610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17487703347275,17534087514045)⟩,⟨powerIntervalFromScaled (54980488048948627/200000000000000000:ℚ) (1490686985701,1494996570521), powerIntervalFromScaled (33071775114163941/100000000000000000:ℚ) (1957547226485,1962395405694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20552378112752,20622667512572), powerIntervalFromScaled (48578231983/34263296000:ℚ) (20888272045595,20961320610160)⟩,⟨powerIntervalFromScaled (122390061754768627/200000000000000000:ℚ) (4848794393044,4854120716296), powerIntervalFromScaled (67344106075313941/100000000000000000:ℚ) (5583737480684,5588674736451)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585), powerIntervalFromScaled (71/128:ℚ) (2866702093783,2883646896752)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (18989231981997,19047033269183), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19123445481994,19182295580619)⟩,⟨powerIntervalFromScaled (27877951331242107/62500000000000000:ℚ) (3042360118437,3047855977778), powerIntervalFromScaled (14901283145993163/31250000000000000:ℚ) (3356943975945,3362506253393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17487703347275,17534087514045), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17641669892338,17689197299377)⟩,⟨powerIntervalFromScaled (18493397364229607/62500000000000000:ℚ) (1661462573526,1665991785636), powerIntervalFromScaled (10235351017111913/31250000000000000:ℚ) (1929810530465,1934631888391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (20888272045595,20961320610160), powerIntervalFromScaled (97528261987/68526592000:ℚ) (21057293518046,21131740279052)⟩,⟨powerIntervalFromScaled (39746951728729607/62500000000000000:ℚ) (5131682032830,5136877298610), powerIntervalFromScaled (328020278571817/488281250000000:ℚ) (5563517195615,5568467212139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2866702093783,2883646896752), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19123445481994,19182295580619), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19258156346114,19318063667032)⟩,⟨powerIntervalFromScaled (449729012425111731/1000000000000000000:ℚ) (3079446484658,3084952645937), powerIntervalFromScaled (480841238289384873/1000000000000000000:ℚ) (3398533970944,3404101586938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17641669892338,17689197299377), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522)⟩,⟨powerIntervalFromScaled (301551453459511731/1000000000000000000:ℚ) (1708493326642,1713078218370), powerIntervalFromScaled (333537769038384873/1000000000000000000:ℚ) (1982199665233,1987071182165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528261987/68526592000:ℚ) (21057293518046,21131740279052), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21227031729620,21302889140572)⟩,⟨powerIntervalFromScaled (643113816030311731/1000000000000000000:ℚ) (5217098013395,5222248999011), powerIntervalFromScaled (679323785643384873/1000000000000000000:ℚ) (5655778285271,5660669177674)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (73/128:ℚ) (3040600256487,3057723414698)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19258156346114,19318063667032), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19393364756402,19454337730376)⟩,⟨powerIntervalFromScaled (226654611429660619/500000000000000000:ℚ) (3115647904857,3121163468630), powerIntervalFromScaled (484739745572731363/1000000000000000000:ℚ) (3439224993166,3444797085037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522), powerIntervalFromScaled (271275118279/205579776000:ℚ) (17951733775062,18001582897960)⟩,⟨powerIntervalFromScaled (153564123816310619/500000000000000000:ℚ) (1755267637367,1759905954931), powerIntervalFromScaled (339464262331131363/1000000000000000000:ℚ) (2034330809792,2039250151830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21227031729620,21302889140572), powerIntervalFromScaled (98271858029/68526592000:ℚ) (21397486980369,21474767527745)⟩,⟨powerIntervalFromScaled (325098380604960619/500000000000000000:ℚ) (5302008779269,5307113645303), powerIntervalFromScaled (686782725309631363/1000000000000000000:ℚ) (5747547483657,5752377303998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (3040600256487,3057723414698), powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19393364756402,19454337730376), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19529070894364,19591117972017)⟩,⟨powerIntervalFromScaled (456787641038360429/1000000000000000000:ℚ) (3150950079839,3156474197915), powerIntervalFromScaled (488536346877917497/1000000000000000000:ℚ) (3479001723248,3484577484505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (17951733775062,18001582897960), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18107831758058,18158859426872)⟩,⟨powerIntervalFromScaled (312624542904360429/1000000000000000000:ℚ) (1801762361679,1806451909733), powerIntervalFromScaled (345310492363417497/1000000000000000000:ℚ) (2086180338635,2091145235522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (21397486980369,21474767527745), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21568659569331,21647375772480)⟩,⟨powerIntervalFromScaled (657199863435060429/1000000000000000000:ℚ) (5386394507386,5391451496610), powerIntervalFromScaled (694162126924217497/1000000000000000000:ℚ) (5838804150721,5843571037641)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859), powerIntervalFromScaled (75/128:ℚ) (3219917487349,3237175387812)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19529070894364,19591117972017), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19665274940974,19728404592735)⟩,⟨powerIntervalFromScaled (115041014532057143/250000000000000000:ℚ) (3185339135863,3190871009968), powerIntervalFromScaled (492230809609564343/1000000000000000000:ℚ) (3517849263557,3523427942562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18107831758058,18158859426872), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18264640863733,18316858917151)⟩,⟨powerIntervalFromScaled (79510036124407143/250000000000000000:ℚ) (1847955008222,1852693649607), powerIntervalFromScaled (351076242051164343/1000000000000000000:ℚ) (2137725249793,2142733494599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21568659569331,21647375772480), powerIntervalFromScaled (99015454071/68526592000:ℚ) (21740549794542,21820714205588)⟩,⟨powerIntervalFromScaled (166030731406232143/250000000000000000:ℚ) (5470235734951,5475243171523), powerIntervalFromScaled (701461770894864343/1000000000000000000:ℚ) (5929528004322,5934230182267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3219917487349,3237175387812), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19665274940974,19728404592735), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19801977076672,19866197792727)⟩,⟨powerIntervalFromScaled (463438267955849227/1000000000000000000:ℚ) (3218801618504,3224340498930), powerIntervalFromScaled (495822904141840619/1000000000000000000:ℚ) (3555753132129,3561334030750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18264640863733,18316858917151), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408)⟩,⟨powerIntervalFromScaled (323374860231749227/1000000000000000000:ℚ) (1893823711281,1898609366712), powerIntervalFromScaled (356761297209940619/1000000000000000000:ℚ) (2188943140279,2193992589025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (21740549794542,21820714205588), powerIntervalFromScaled (24846813023/17131648000:ℚ) (21913157953035,21994783156780)⟩,⟨powerIntervalFromScaled (670965753312649227/1000000000000000000:ℚ) (5553513351175,5558469639831), powerIntervalFromScaled (708681440547140619/1000000000000000000:ℚ) (6019699112176,6024334890599)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (77/128:ℚ) (3404671393221,3422018823671)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19801977076672,19866197792727), powerIntervalFromScaled (71279023723/51394944000:ℚ) (19939177481373,20004497771614)⟩,⟨powerIntervalFromScaled (466610066940645001/1000000000000000000:ℚ) (3251324486855,3256869671098), powerIntervalFromScaled (499312403743156387/1000000000000000000:ℚ) (3592699256957,3598281729219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18580393720885,18635028198983)⟩,⟨powerIntervalFromScaled (328628500455245001/1000000000000000000:ℚ) (1939347205770,1944177853462), powerIntervalFromScaled (362365446480056387/1000000000000000000:ℚ) (2239812183299,2244900754536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (21913157953035,21994783156780), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22086484340856,22169582954681)⟩,⟨powerIntervalFromScaled (677728154576945001/1000000000000000000:ℚ) (5636208589385,5641112214619), powerIntervalFromScaled (715820922049856387/1000000000000000000:ℚ) (6109297884189,6113865656752)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3404671393221,3422018823671), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (19939177481373,20004497771614), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20076876334469,20143304728440)⟩,⟨powerIntervalFromScaled (469679254029918759/1000000000000000000:ℚ) (3282895108114,3288445939495), powerIntervalFromScaled (502699084501861051/1000000000000000000:ℚ) (3628673970612,3634257421327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18580393720885,18635028198983), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18739338108357,18795198695958)⟩,⟨powerIntervalFromScaled (333800877981118759/1000000000000000000:ℚ) (1984504804059,1989378479311), powerIntervalFromScaled (367888481253661051/1000000000000000000:ℚ) (2290311107071,2295436781415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22086484340856,22169582954681), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22260529253066,22345113926837)⟩,⟨powerIntervalFromScaled (684409939978218759/1000000000000000000:ℚ) (5718303019529,5723152544759), powerIntervalFromScaled (722880004341561051/1000000000000000000:ℚ) (6198305065134,6202803308896)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (79/128:ℚ) (3594879172431,3612269354263)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20076876334469,20143304728440), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20215073814829,20282618861677)⟩,⟨powerIntervalFromScaled (472645630636015753/1000000000000000000:ℚ) (3313501252494,3319057118772), powerIntervalFromScaled (505982725256375501/1000000000000000000:ℚ) (3663664005201,3669247888585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18739338108357,18795198695958), powerIntervalFromScaled (277967482657/205579776000:ℚ) (18898994890518,18956093565160)⟩,⟨powerIntervalFromScaled (338891808024815753/1000000000000000000:ℚ) (2029276374472,2034191169197), powerIntervalFromScaled (373330195604675501/1000000000000000000:ℚ) (2340419175105,2345579994728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22260529253066,22345113926837), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22435292983748,22521376399721)⟩,⟨powerIntervalFromScaled (691010922495715753/1000000000000000000:ℚ) (5799778541014,5804572607750), powerIntervalFromScaled (729858479060775501/1000000000000000000:ℚ) (6286701727678,6291129002275)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3594879172431,3612269354263), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20215073814829,20282618861677), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20353770100805,20422440369230)⟩,⟨powerIntervalFromScaled (475509000575992207/1000000000000000000:ℚ) (3343131088454,3348691420431), powerIntervalFromScaled (509163107527128561/1000000000000000000:ℚ) (3697656487617,3703240305905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (18898994890518,18956093565160), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178)⟩,⟨powerIntervalFromScaled (343901108144892207/1000000000000000000:ℚ) (2073642321304,2078596383523), powerIntervalFromScaled (378690386221928561/1000000000000000000:ℚ) (2390116167835,2395310235922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22435292983748,22521376399721), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22610775826015,22698370698739)⟩,⟨powerIntervalFromScaled (697530917467892207/1000000000000000000:ℚ) (5880617375890,5885354702885), powerIntervalFromScaled (736756140478028561/1000000000000000000:ℚ) (6374469265714,6378824212530)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (81/128:ℚ) (3790557634518,3807942254227)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20353770100805,20422440369230), powerIntervalFromScaled (962806773/685265920:ℚ) (20492965370234,20562769448441)⟩,⟨powerIntervalFromScaled (478269170013575437/1000000000000000000:ℚ) (3371773178253,3377337448358), powerIntervalFromScaled (128060003862972319/250000000000000000:ℚ) (3730638935106,3736222237141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19220446898379,19280057817367)⟩,⟨powerIntervalFromScaled (348828598184675437/1000000000000000000:ℚ) (2117583566214,2122575099509), powerIntervalFromScaled (95992213086122319/250000000000000000:ℚ) (2439382365471,2444607845642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22610775826015,22698370698739), powerIntervalFromScaled (101246242197/68526592000:ℚ) (22786978072016,22876097148242)⟩,⟨powerIntervalFromScaled (703969742534575437/1000000000000000000:ℚ) (5960802062343,5965481444741), powerIntervalFromScaled (185893196357997319/250000000000000000:ℚ) (6461589388016,6465870729348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3790557634518,3807942254227), powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20492965370234,20562769448441), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20632659800442,20703606296088)⟩,⟨powerIntervalFromScaled (240462973701433291/500000000000000000:ℚ) (3399416473777,3404984194651), powerIntervalFromScaled (257606617860919829/500000000000000000:ℚ) (3762599251078,3768181630903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19220446898379,19280057817367), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859)⟩,⟨powerIntervalFromScaled (176837050108683291/500000000000000000:ℚ) (2161081530899,2166108793831), powerIntervalFromScaled (194582697849469829/500000000000000000:ℚ) (2488198531973,2493453647671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (22786978072016,22876097148242), powerIntervalFromScaled (50809020109/34263296000:ℚ) (22963900012946,23054556071529)⟩,⟨powerIntervalFromScaled (355163608790533291/500000000000000000:ℚ) (6040315448473,6044935756950), powerIntervalFromScaled (375154106632969829/500000000000000000:ℚ) (6548044112152,6552250650365)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522), powerIntervalFromScaled (83/128:ℚ) (3991723218542,4009052457765)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20632659800442,20703606296088), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20772853568249,20844951108393)⟩,⟨powerIntervalFromScaled (96695828686899743/200000000000000000:ℚ) (3426050312662,3431621035727), powerIntervalFromScaled (103616511504318439/200000000000000000:ℚ) (3793525721221,3799106816650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19544752252238,19606923737573)⟩,⟨powerIntervalFromScaled (71687487698419743/200000000000000000:ℚ) (2204118120914,2209179426407), powerIntervalFromScaled (78855964087918439/200000000000000000:ℚ) (2536545900070,2541828933922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (22963900012946,23054556071529), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23141541939047,23233747790856)⟩,⟨powerIntervalFromScaled (143320632936979743/200000000000000000:ℚ) (6119140686374,6123700866269), powerIntervalFromScaled (151392445153578439/200000000000000000:ℚ) (6633815758685,6637946375360)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3991723218542,4009052457765), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20772853568249,20844951108393), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20913546849966,20986804081024)⟩,⟨powerIntervalFromScaled (242964285491849629/500000000000000000:ℚ) (3451664414685,3457237728702), powerIntervalFromScaled (260423886235318601/500000000000000000:ℚ) (3823407009851,3828986501036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19544752252238,19606923737573), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222)⟩,⟨powerIntervalFromScaled (181559219691299629/500000000000000000:ℚ) (2246675710565,2251769425267), powerIntervalFromScaled (199655966545218601/500000000000000000:ℚ) (2584406157217,2589715450373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23141541939047,23233747790856), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23319904139617,23413672627445)⟩,⟨powerIntervalFromScaled (361398704031749629/500000000000000000:ℚ) (6197261226450,6201760296896), powerIntervalFromScaled (381767313556368601/500000000000000000:ℚ) (6718886945623,6722940600703)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (85/128:ℚ) (4198392010100,4215614574370)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20913546849966,20986804081024), powerIntervalFromScaled (4302470131/3023232000:ℚ) (21054739821405,21129165409098)⟩,⟨powerIntervalFromScaled (48827404505946947/100000000000000000:ℚ) (3476248878405,3481824408024), powerIntervalFromScaled (104701734913361449/200000000000000000:ℚ) (3852232156515,3857809764497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19871913442160,19936694088323)⟩,⟨powerIntervalFromScaled (36771693133756947/100000000000000000:ℚ) (2288737128785,2293861672391), powerIntervalFromScaled (80852308497861449/200000000000000000:ℚ) (2631761432449,2637095383883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23319904139617,23413672627445), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23498986903020,23594330901487)⟩,⟨powerIntervalFromScaled (72890977402456947/100000000000000000:ℚ) (6274660812005,6279097865048), powerIntervalFromScaled (154005044761141449/200000000000000000:ℚ) (6803240583105,6807216314027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4198392010100,4215614574370), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (21054739821405,21129165409098), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21196432657876,21272035287183)⟩,⟨powerIntervalFromScaled (122628845689132483/250000000000000000:ℚ) (3499794178058,3505371582362), powerIntervalFromScaled (5260650601313331/10000000000000000:ℚ) (3879990572820,3885566058076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19871913442160,19936694088323), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207)⟩,⟨powerIntervalFromScaled (93058186208007483/250000000000000000:ℚ) (2330285645895,2335439490454), powerIntervalFromScaled (4091284597337331/10000000000000000:ℚ) (2678594284025,2683951349827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23498986903020,23594330901487), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23678790516687,23775722932151)⟩,⟨powerIntervalFromScaled (183735022729507483/250000000000000000:ℚ) (6351323474061,6355697673777), powerIntervalFromScaled (7764338246281331/10000000000000000:ℚ) (6886859868321,6890756789146)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (87/128:ℚ) (4410579757183,4427642903456)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21196432657876,21272035287183), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21338625534197,21415413909303)⟩,⟨powerIntervalFromScaled (15395387600242823/31250000000000000:ℚ) (3522291160692,3527870131726), powerIntervalFromScaled (66064590969613271/125000000000000000:ℚ) (3906672039507,3912245200485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20201932940762,20269371613026)⟩,⟨powerIntervalFromScaled (5885401755019849/15625000000000000:ℚ) (2371304961215,2376486630410), powerIntervalFromScaled (51739062266150771/125000000000000000:ℚ) (2724887687842,2730266380480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23678790516687,23775722932151), powerIntervalFromScaled (103477030323/68526592000:ℚ) (23859315267124,23957849037594)⟩,⟨powerIntervalFromScaled (11576377954513599/15625000000000000:ℚ) (6427233526392,6431544107997), powerIntervalFromScaled (97845030073250771/125000000000000000:ℚ) (6969728280650,6973545581190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4410579757183,4427642903456), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21338625534197,21415413909303), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21481318624689,21559301468943)⟩,⟨powerIntervalFromScaled (12367123188489451/25000000000000000:ℚ) (3543731043533,3549311304829), powerIntervalFromScaled (530863478256530273/1000000000000000000:ℚ) (3932266703731,3937837375374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20201932940762,20269371613026), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763)⟩,⟨powerIntervalFromScaled (9525391704901951/25000000000000000:ℚ) (2411779191439,2416987259844), powerIntervalFromScaled (418613473138530273/1000000000000000000:ℚ) (2770625026529,2776023914095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (23859315267124,23957849037594), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24040561439921,24140709534962)⟩,⟨powerIntervalFromScaled (18668847520806951/25000000000000000:ℚ) (6502375560785,6506621829740), powerIntervalFromScaled (789004284858430273/1000000000000000000:ℚ) (7051829576999,7055566521932)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21481318624689,21559301468943), powerIntervalFromScaled (74073476479/51394944000:ℚ) (21624512103184,21703698159048)⟩,⟨powerIntervalFromScaled (31038298676723981/62500000000000000:ℚ) (3564105411572,3569686716663), powerIntervalFromScaled (533105114614367147/1000000000000000000:ℚ) (3956765076554,3962333128816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20534813203479,20604959036238)⟩,⟨powerIntervalFromScaled (24080153046205231/62500000000000000:ℚ) (2451692859718,2456925952036), powerIntervalFromScaled (423231202333367147/1000000000000000000:ℚ) (2815790079200,2821207784636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24040561439921,24140709534962), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24222529319756,24324304740401)⟩,⟨powerIntervalFromScaled (47033566271923981/62500000000000000:ℚ) (6576734442502,6580915773617), powerIntervalFromScaled (795165772749667147/1000000000000000000:ℚ) (7133147787341,7136803715325)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (74073476479/51394944000:ℚ) (21624512103184,21703698159048), powerIntervalFromScaled (12384391257/8565824000:ℚ) (21768206143029,21848604172029)⟩,⟨powerIntervalFromScaled (498435782053819647/1000000000000000000:ℚ) (3583406215365,3588988346290), powerIntervalFromScaled (535241441937958529/1000000000000000000:ℚ) (3980158030645,3985723367000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20534813203479,20604959036238), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120)⟩,⟨powerIntervalFromScaled (389465892083319647/1000000000000000000:ℚ) (2491030885404,2496287675689), powerIntervalFromScaled (427765505347058529/1000000000000000000:ℚ) (2860367011797,2865802212102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24222529319756,24324304740401), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24405219190399,24508634969061)⟩,⟨powerIntervalFromScaled (758237503711019647/1000000000000000000:ℚ) (6650295305922,6654411142447), powerIntervalFromScaled (801244521641158529/1000000000000000000:ℚ) (7213667210435,7217241533217)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (21768206143029,21848604172029), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22057096597726,22139944933604)⟩,⟨powerIntervalFromScaled (19493883045425741/40000000000000000:ℚ) (3466526000212,3472100685215), powerIntervalFromScaled (551864790796541951/1000000000000000000:ℚ) (4163691174112,4169228062138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062)⟩,⟨powerIntervalFromScaled (15230366009573741/40000000000000000:ℚ) (2409386310367,2414592846865), powerIntervalFromScaled (449250511942341951/1000000000000000000:ℚ) (3074618425993,3080123284663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24405219190399,24508634969061), powerIntervalFromScaled (26334005107/17131648000:ℚ) (24772766034707,24879501751723)⟩,⟨powerIntervalFromScaled (30041935234905741/40000000000000000:ℚ) (6557567279083,6561765471397), powerIntervalFromScaled (825820472608441951/1000000000000000000:ℚ) (7542146354409,7545373817413)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22057096597726,22139944933604), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22347991365907,22433325282382)⟩,⟨powerIntervalFromScaled (49015620255740751/100000000000000000:ℚ) (3496017544753,3501594664581), powerIntervalFromScaled (555711173480187633/1000000000000000000:ℚ) (4206535377068,4212063837482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197)⟩,⟨powerIntervalFromScaled (38839682877630751/100000000000000000:ℚ) (2480959056956,2486209870171), powerIntervalFromScaled (458046256561687633/1000000000000000000:ℚ) (3163755137243,3169282209546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (24772766034707,24879501751723), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25143204225137,25253312384519)⟩,⟨powerIntervalFromScaled (76172314625550751/100000000000000000:ℚ) (6695404898944,6699479961568), powerIntervalFromScaled (837709883693887633/1000000000000000000:ℚ) (7702738023349,7705787959348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22347991365907,22433325282382), powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714)⟩,⟨powerIntervalFromScaled (492542478336737463/1000000000000000000:ℚ) (3521132821952,3526711717651), powerIntervalFromScaled (111826672185426961/200000000000000000:ℚ) (4244772901104,4250293281021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211)⟩,⟨powerIntervalFromScaled (395697908237137463/1000000000000000000:ℚ) (2550004162181,2555294717519), powerIntervalFromScaled (93301124835366961/200000000000000000:ℚ) (3250251882729,3255796866969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25143204225137,25253312384519), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25516535999871,25630069353531)⟩,⟨powerIntervalFromScaled (772063764259737463/1000000000000000000:ℚ) (6829803782575,6833754645903), powerIntervalFromScaled (169853124481766961/200000000000000000:ℚ) (7859861488198,7862732820744)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714), powerIntervalFromScaled (38084658023/25697472000:ℚ) (22935799313248,23026210814696)⟩,⟨powerIntervalFromScaled (24725229760698327/50000000000000000:ℚ) (3541827135036,3547407289731), powerIntervalFromScaled (562129880645243423/1000000000000000000:ℚ) (4278345487290,4283858341739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123)⟩,⟨powerIntervalFromScaled (20133059156673327/50000000000000000:ℚ) (2616419797096,2621745902750), powerIntervalFromScaled (474627255387943423/1000000000000000000:ℚ) (3333997850808,3339556848894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25516535999871,25630069353531), powerIntervalFromScaled (53783404277/34263296000:ℚ) (25892763583173,26009775129549)⟩,⟨powerIntervalFromScaled (39103450674628327/50000000000000000:ℚ) (6960658539914,6964484627776), powerIntervalFromScaled (860486312130543423/1000000000000000000:ℚ) (8013402112197,8016094315952)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (22935799313248,23026210814696), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23232715208946,23325719014258)⟩,⟨powerIntervalFromScaled (496041270732674169/1000000000000000000:ℚ) (3558061550185,3563642564120), powerIntervalFromScaled (282349644725836743/500000000000000000:ℚ) (4307200421827,4312706488951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539)⟩,⟨powerIntervalFromScaled (409285472923174169/1000000000000000000:ℚ) (2680109591646,2685467384458), powerIntervalFromScaled (241204909589886743/500000000000000000:ℚ) (3414887450056,3420456953206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (25892763583173,26009775129549), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26271889185569,26392432168276)⟩,⟨powerIntervalFromScaled (791737697725174169/1000000000000000000:ℚ) (7087867668483,7091568883180), powerIntervalFromScaled (435685302426736743/500000000000000000:ℚ) (8163249113482,8165762199469)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23232715208946,23325719014258), powerIntervalFromScaled (755890199/503872000:ℚ) (23531640851379,23627272833259)⟩,⟨powerIntervalFromScaled (497151247233803357/1000000000000000000:ℚ) (3569802885700,3575384451025), powerIntervalFromScaled (70855021539093121/125000000000000000:ℚ) (4331290511076,4336790687077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889)⟩,⟨powerIntervalFromScaled (415569621018603357/1000000000000000000:ℚ) (2740982438473,2746368369451), powerIntervalFromScaled (61231501471968121/125000000000000000:ℚ) (3492820128312,3498397002457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26271889185569,26392432168276), powerIntervalFromScaled (3207470607/2015488000:ℚ) (26653915004026,26778042910519)⟩,⟨powerIntervalFromScaled (801068644896103357/1000000000000000000:ℚ) (7211333457959,7214910165200), powerIntervalFromScaled (110239647504843121/125000000000000000:ℚ) (8309295470941,8311629971676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (755890199/503872000:ℚ) (23531640851379,23627272833259), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23832577580479,23930873759578)⟩,⟨powerIntervalFromScaled (99566658181297607/200000000000000000:ℚ) (3577023712888,3582605588214), powerIntervalFromScaled (568551141251397457/1000000000000000000:ℚ) (4350574066643,4356069380475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668)⟩,⟨powerIntervalFromScaled (84302498770077607/200000000000000000:ℚ) (2798952318699,2804363138202), powerIntervalFromScaled (496952555560397457/1000000000000000000:ℚ) (3567700210614,3573281681506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (26653915004026,26778042910519), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27038843222128,27166609782386)⟩,⟨powerIntervalFromScaled (162012141234237607/200000000000000000:ℚ) (7330961902459,7334414916191), powerIntervalFromScaled (892124743532197457/1000000000000000000:ℚ) (8451437837385,8453594791901)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23832577580479,23930873759578), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24440489622568,24544222846341)⟩,⟨powerIntervalFromScaled (467613843592305501/1000000000000000000:ℚ) (3261638851534,3267185931669), powerIntervalFromScaled (600600791631964279/1000000000000000000:ℚ) (4716830911890,4722209898550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215)⟩,⟨powerIntervalFromScaled (396640632685705501/1000000000000000000:ℚ) (2558963684418,2564259187208), powerIntervalFromScaled (540046588019364279/1000000000000000000:ℚ) (4032936475946,4038494920732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27038843222128,27166609782386), powerIntervalFromScaled (27821197191/17131648000:ℚ) (27817415525710,27952621547023)⟩,⟨powerIntervalFromScaled (788240407757205501/1000000000000000000:ℚ) (7041768969472,7045515839304), powerIntervalFromScaled (941440661700164279/1000000000000000000:ℚ) (9148977299971,9150211590289)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24440489622568,24544222846341), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25056461912430,25165778021409)⟩,⟨powerIntervalFromScaled (232780225650639277/500000000000000000:ℚ) (3240550342605,3246093493435), powerIntervalFromScaled (120454295439814139/200000000000000000:ℚ) (4736182789190,4741554399529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179)⟩,⟨powerIntervalFromScaled (202771538683039277/500000000000000000:ℚ) (2644067474411,2649407621081), powerIntervalFromScaled (110623203735214139/200000000000000000:ℚ) (4177612908605,4183147131166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (27817415525710,27952621547023), powerIntervalFromScaled (7048248803/4282912000:ℚ) (28607623303770,28750486584041)⟩,⟨powerIntervalFromScaled (401626520807739277/500000000000000000:ℚ) (7240335975593,7243882969029), powerIntervalFromScaled (192148466692454139/200000000000000000:ℚ) (9426788542092,9427632570155)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25056461912430,25165778021409), powerIntervalFromScaled (4018049759/2569747200:ℚ) (25680504916159,25795550909607)⟩,⟨powerIntervalFromScaled (23088572910545769/50000000000000000:ℚ) (3201752742526,3207288119576), powerIntervalFromScaled (60220190492928253/100000000000000000:ℚ) (4735376411735,4740748331837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027)⟩,⟨powerIntervalFromScaled (20652906124205769/50000000000000000:ℚ) (2716601508994,2721976418868), powerIntervalFromScaled (56480040657128253/100000000000000000:ℚ) (4308337260634,4313843054333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (28607623303770,28750486584041), powerIntervalFromScaled (28564793233/17131648000:ℚ) (29409483560289,29560223791710)⟩,⟨powerIntervalFromScaled (40844379867245769/50000000000000000:ℚ) (7422206988657,7425563665747), powerIntervalFromScaled (97866919313958253/100000000000000000:ℚ) (9687193258766,9687660209465)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (4018049759/2569747200:ℚ) (25680504916159,25795550909607), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26312628991169,26433553016399)⟩,⟨powerIntervalFromScaled (456238079381416383/1000000000000000000:ℚ) (3145364121701,3150886926340), powerIntervalFromScaled (150095504440034343/250000000000000000:ℚ) (4714298698486,4719678641450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480)⟩,⟨powerIntervalFromScaled (419177750423916383/1000000000000000000:ℚ) (2776131502163,2781532743421), powerIntervalFromScaled (143772633417059343/250000000000000000:ℚ) (4424529839210,4430005309103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (29409483560289,29560223791710), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30223013100822,30381851850233)⟩,⟨powerIntervalFromScaled (829135943794416383/1000000000000000000:ℚ) (7586819361584,7589997955997), powerIntervalFromScaled (248802975285884343/250000000000000000:ℚ) (9929506741179,9929613282141)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26312628991169,26433553016399), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (187941449558337231/500000000000000000:ℚ) (2364044680957,2369221504260), powerIntervalFromScaled (662251553534164861/1000000000000000000:ℚ) (5447531575872,5452552624852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (175412650469987231/500000000000000000:ℚ) (2135473466353,2140479857212), powerIntervalFromScaled (662251553534164861/1000000000000000000:ℚ) (5447531575872,5452552624852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30223013100822,30381851850233), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (383460655040987231/500000000000000000:ℚ) (6762859020157,6766872253704), powerIntervalFromScaled (1094907939101364861/1000000000000000000:ℚ) (11427518859796,11429835414881)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T9Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T9Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T9Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T9Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T9Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T9Pack4Fast.wy smallRowParametersB1T9Pack4Fast.wz smallRowParametersB1T9Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6770193273129/8000000000000:ℚ),(6499321273129/8000000000000:ℚ),(-16537/62500:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (878599358758542591/1000000000000000000:ℚ) (8263261363499,8265652577604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (51477517/151161600:ℚ) (1019091910897,1030128951944)⟩,⟨powerIntervalFromScaled (763451081927190937/1000000000000000000:ℚ) (6717803376311,6721858021974), powerIntervalFromScaled (859744764626929217/1000000000000000000:ℚ) (8003225548158,8005929763299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1363246920192,1376121312082)⟩,⟨powerIntervalFromScaled (728851845913390937/1000000000000000000:ℚ) (6273925831866,6278363480655), powerIntervalFromScaled (826025978428129217/1000000000000000000:ℚ) (7544912894559,7548137342816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984)⟩,⟨powerIntervalFromScaled (676569385823190937/1000000000000000000:ℚ) (5622010490674,5626923289314), powerIntervalFromScaled (785453355221829217/1000000000000000000:ℚ) (7005101418188,7008884276387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (1019091910897,1030128951944), powerIntervalFromScaled (837540147/2141456000:ℚ) (1366685334559,1379575805913)⟩,⟨powerIntervalFromScaled (19816187089430781/25000000000000000:ℚ) (7099875638842,7103564886410), powerIntervalFromScaled (442403892294360959/500000000000000000:ℚ) (8349469001786,8351753693535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1363246920192,1376121312082), powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407)⟩,⟨powerIntervalFromScaled (18968327640695781/25000000000000000:ℚ) (6656703178009,6660813250733), powerIntervalFromScaled (425196141829610959/500000000000000000:ℚ) (7875235213414,7878088813398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984), powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374)⟩,⟨powerIntervalFromScaled (17335860950778281/25000000000000000:ℚ) (5829784727711,5834557931532), powerIntervalFromScaled (399155814463410959/500000000000000000:ℚ) (7174781679941,7178395583582)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1366685334559,1379575805913), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1560764800516,1574499307463)⟩,⟨powerIntervalFromScaled (165575507412012283/200000000000000000:ℚ) (7569853469353,7573050670118), powerIntervalFromScaled (17475907594893429/20000000000000000:ℚ) (8196753035503,8199225500264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1890173713759,1905085392266)⟩,⟨powerIntervalFromScaled (158963785715952283/200000000000000000:ℚ) (7128562242117,7132222776179), powerIntervalFromScaled (16800408566269429/20000000000000000:ℚ) (7734072857758,7737087559700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176)⟩,⟨powerIntervalFromScaled (144487946977752283/200000000000000000:ℚ) (6192741661978,6197244308690), powerIntervalFromScaled (15498104756693429/20000000000000000:ℚ) (6866885083457,6870800970822)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1560764800516,1574499307463), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1768504568910,1783015890017)⟩,⟨powerIntervalFromScaled (41545191450592179/50000000000000000:ℚ) (7610674684191,7613827019468), powerIntervalFromScaled (54739637140495589/62500000000000000:ℚ) (8224958140196,8227396247318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1890173713759,1905085392266), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076)⟩,⟨powerIntervalFromScaled (39952427400297179/50000000000000000:ℚ) (7184545706288,7188149701264), powerIntervalFromScaled (52680831432726839/62500000000000000:ℚ) (7773090823878,7776061383793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063)⟩,⟨powerIntervalFromScaled (35960221890362179/50000000000000000:ℚ) (6151908599389,6156443329657), powerIntervalFromScaled (48167641126164339/62500000000000000:ℚ) (6811798431452,6815766167928)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1768504568910,1783015890017), powerIntervalFromScaled (159992501/342632960:ℚ) (1990001652823,2005214019021)⟩,⟨powerIntervalFromScaled (830268710113523191/1000000000000000000:ℚ) (7602101805351,7605263590424), powerIntervalFromScaled (874232994688789277/1000000000000000000:ℚ) (8202804405641,8205269511384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2292238627575,2308221431552)⟩,⟨powerIntervalFromScaled (799967968860423191/1000000000000000000:ℚ) (7196733828661,7200325426758), powerIntervalFromScaled (842474520501489277/1000000000000000000:ℚ) (7767399197568,7770376215087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548)⟩,⟨powerIntervalFromScaled (712272579060823191/1000000000000000000:ℚ) (6064713830683,6069315693511), powerIntervalFromScaled (762778835496289277/1000000000000000000:ℚ) (6709086480204,6713149085080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1990001652823,2005214019021), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2225348291320,2241177758275)⟩,⟨powerIntervalFromScaled (825987723404658883/1000000000000000000:ℚ) (7544397876848,7547622886445), powerIntervalFromScaled (34760427835469879/40000000000000000:ℚ) (8130683865530,8133236235034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2292238627575,2308221431552), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496)⟩,⟨powerIntervalFromScaled (797596154382558883/1000000000000000000:ℚ) (7165305875343,7168929375907), powerIntervalFromScaled (33551479936461879/40000000000000000:ℚ) (7717340403695,7720373944213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548), powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242)⟩,⟨powerIntervalFromScaled (701661227507958883/1000000000000000000:ℚ) (5932013263873,5936713639448), powerIntervalFromScaled (30048628420457879/40000000000000000:ℚ) (6559720797426,6563917099536)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2225348291320,2241177758275), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2474632425105,2490987210710)⟩,⟨powerIntervalFromScaled (32723162014612441/40000000000000000:ℚ) (7438168560367,7441508209968), powerIntervalFromScaled (430094825438460369/500000000000000000:ℚ) (8009330407742,8012027419676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496), powerIntervalFromScaled (371798021/685265920:ℚ) (2735455365525,2752232718174)⟩,⟨powerIntervalFromScaled (31678179984756441/40000000000000000:ℚ) (7090728573639,7094426939956), powerIntervalFromScaled (415928419267560369/500000000000000000:ℚ) (7623544299628,7626682421401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242), powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432)⟩,⟨powerIntervalFromScaled (27495598231724441/40000000000000000:ℚ) (5755039275001,5759864011045), powerIntervalFromScaled (368008446643260369/500000000000000000:ℚ) (6365044195537,6369406997619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2474632425105,2490987210710), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2737938103194,2754718895029)⟩,⟨powerIntervalFromScaled (8065639733170507/10000000000000000:ℚ) (7284366938462,7287868484833), powerIntervalFromScaled (423898174238334951/500000000000000000:ℚ) (7839827199896,7842721572273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2735455365525,2752232718174), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984)⟩,⟨powerIntervalFromScaled (7830673168215507/10000000000000000:ℚ) (6973758712657,6977572102526), powerIntervalFromScaled (410857027217334951/500000000000000000:ℚ) (7486933788822,7490221095644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482)⟩,⟨powerIntervalFromScaled (6694813201717507/10000000000000000:ℚ) (5535413366391,5540380933781), powerIntervalFromScaled (358605192161734951/500000000000000000:ℚ) (6126784720935,6131338987722)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2737938103194,2754718895029), powerIntervalFromScaled (762384863/1284873600:ℚ) (3306932886840,3324239016886)⟩,⟨powerIntervalFromScaled (381144121306765363/500000000000000000:ℚ) (6702727349815,6706795750254), powerIntervalFromScaled (84016718804273667/100000000000000000:ℚ) (7736064545387,7739077001292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946)⟩,⟨powerIntervalFromScaled (372570658953765363/500000000000000000:ℚ) (6481689768371,6485953873820), powerIntervalFromScaled (81669837093213667/100000000000000000:ℚ) (7419672988668,7423032364198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554)⟩,⟨powerIntervalFromScaled (306165093473365363/500000000000000000:ℚ) (4853231539446,4858555996480), powerIntervalFromScaled (70313396792683667/100000000000000000:ℚ) (5950374192804,5955061203739)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3306932886840,3324239016886), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (398498355658112769/500000000000000000:ℚ) (7157369902097,7161001425462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (389928076175462769/500000000000000000:ℚ) (6931648661302,6935502735362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (323485914248062769/500000000000000000:ℚ) (5263293442344,5268419594425)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283)⟩,⟨powerIntervalFromScaled (3331618596717/10000000000000:ℚ) (1978907759165,1983776186804), powerIntervalFromScaled (29062007141855559/40000000000000000:ℚ) (6244745157750,6249206353623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813)⟩,⟨powerIntervalFromScaled (3857337171187/10000000000000:ℚ) (2455926560602,2461162249111), powerIntervalFromScaled (29062007141855559/40000000000000000:ℚ) (6244745157750,6249206353623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632)⟩,⟨powerIntervalFromScaled (64831688273/625000000000:ℚ) (354415474494,356215366735), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (595253509878509063/1000000000000000000:ℚ) (4655063878572,4660465601164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781)⟩,⟨powerIntervalFromScaled (3874507654114121/40000000000000000:ℚ) (320377491923,322053839275), powerIntervalFromScaled (648008514409009063/1000000000000000000:ℚ) (5275728911414,5280848273269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (365071076491709063/1000000000000000000:ℚ) (2264505412968,2269612340603)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (453519761/377904000:ℚ) (14694102754036,14720929056756)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (325661783175407793/1000000000000000000:ℚ) (1913597462315,1918402862526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181)⟩,⟨powerIntervalFromScaled (94928960715057409/1000000000000000000:ℚ) (310995118900,312636467420), powerIntervalFromScaled (455937521135807793/1000000000000000000:ℚ) (3142310479357,3147832559627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (398728622836042591/1000000000000000000:ℚ) (2578843585493,2584149896212)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14694102754036,14720929056756), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16030958299014,16066854336844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4244183761913049/25000000000000000:ℚ) (732581837825,735491801830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511)⟩,⟨powerIntervalFromScaled (36054723085277681/250000000000000000:ℚ) (576042407701,578541468037), powerIntervalFromScaled (8713910980213049/25000000000000000:ℚ) (2115148847695,2120138341263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373)⟩,⟨powerIntervalFromScaled (3544610505386951/25000000000000000:ℚ) (561767636953,564226242072), powerIntervalFromScaled (97639765411272319/250000000000000000:ℚ) (2501343380868,2506606227013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16030958299014,16066854336844), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (139160828352562537/1000000000000000000:ℚ) (546513499447,548928263558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292)⟩,⟨powerIntervalFromScaled (125252026861232853/1000000000000000000:ℚ) (467944775128,470123041520), powerIntervalFromScaled (344657699840162537/1000000000000000000:ℚ) (2080370012397,2085329902583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937)⟩,⟨powerIntervalFromScaled (186326822555637463/1000000000000000000:ℚ) (840299925193,843462251029), powerIntervalFromScaled (452388082803267147/1000000000000000000:ℚ) (3106320771829,3111833974418)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211), powerIntervalFromScaled (34087603433/25697472000:ℚ) (18151386393820,18202744050809)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (79783204256543423/1000000000000000000:ℚ) (240707915707,242072351443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101)⟩,⟨powerIntervalFromScaled (170665234514256577/1000000000000000000:ℚ) (738299830792,741223766977), powerIntervalFromScaled (288471834579825831/1000000000000000000:ℚ) (1600398952516,1604852846029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568)⟩,⟨powerIntervalFromScaled (284862256040074169/1000000000000000000:ℚ) (1570970543686,1575386883511), powerIntervalFromScaled (429061512932443423/1000000000000000000:ℚ) (2873149429297,2878589451059)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (34087603433/25697472000:ℚ) (18151386393820,18202744050809), powerIntervalFromScaled (3473725537/2569747200:ℚ) (18889034536624,18946055782952)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12339808410255621/125000000000000000:ℚ) (329465519323,331175368529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813)⟩,⟨powerIntervalFromScaled (20887576528981879/125000000000000000:ℚ) (715683802888,718552077135), powerIntervalFromScaled (57768120085642393/200000000000000000:ℚ) (1603415325059,1607873021083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153)⟩,⟨powerIntervalFromScaled (61262026922797607/200000000000000000:ℚ) (1748380472637,1753011043698), powerIntervalFromScaled (56893882225268121/125000000000000000:ℚ) (3134324603319,3139844767929)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (18889034536624,18946055782952), powerIntervalFromScaled (11795635769/8565824000:ℚ) (19642156032238,19705101612378)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (116688668235664279/1000000000000000000:ℚ) (421562704923,423592121065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512)⟩,⟨powerIntervalFromScaled (164924824250935721/1000000000000000000:ℚ) (701990996064,704825043965), powerIntervalFromScaled (290601123107894499/1000000000000000000:ℚ) (1617840912232,1622316674628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779)⟩,⟨powerIntervalFromScaled (326795280375205501/1000000000000000000:ℚ) (1923422630863,1928237726282), powerIntervalFromScaled (480290968875764279/1000000000000000000:ℚ) (3392803036994,3398369963435)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (19642156032238,19705101612378), powerIntervalFromScaled (71423466551/51394944000:ℚ) (20024529173690,20090535781173)⟩,⟨powerIntervalFromScaled (17466467084954443/1000000000000000000:ℚ) (25652335057,25885497597), powerIntervalFromScaled (18949450635094139/200000000000000000:ℚ) (310118100659,311756155834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17149937148539,17193836069297)⟩,⟨powerIntervalFromScaled (38984543602425861/200000000000000000:ℚ) (898057991953,901346797816), powerIntervalFromScaled (262022355007945557/1000000000000000000:ℚ) (1388894682549,1393059418263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656)⟩,⟨powerIntervalFromScaled (378049562519354443/1000000000000000000:ℚ) (2384157118339,2389347283082), powerIntervalFromScaled (92388023844754139/200000000000000000:ℚ) (3203476558603,3209012296127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (71423466551/51394944000:ℚ) (20024529173690,20090535781173), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20410782452320,20479916564510)⟩,⟨powerIntervalFromScaled (11982203206739277/500000000000000000:ℚ) (40887334346,41229810129), powerIntervalFromScaled (102482863492076379/1000000000000000000:ℚ) (348149350145,349926887362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17149937148539,17193836069297), powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296)⟩,⟨powerIntervalFromScaled (195349955929323621/1000000000000000000:ℚ) (900960778289,904255788592), powerIntervalFromScaled (131747398050810723/500000000000000000:ℚ) (1400413932565,1404595613711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656), powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639)⟩,⟨powerIntervalFromScaled (194038161930889277/500000000000000000:ℚ) (2477942082700,2483191093443), powerIntervalFromScaled (473270062704976379/1000000000000000000:ℚ) (3319955573108,3325512446274)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20410782452320,20479916564510), powerIntervalFromScaled (57037467/40309760:ℚ) (20800919734767,20873248253000)⟩,⟨powerIntervalFromScaled (241719584840159/8000000000000000:ℚ) (57537084169,57988966424), powerIntervalFromScaled (10997163926858253/100000000000000000:ℚ) (386288128730,388199179708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17763787758966,17812226486992)⟩,⟨powerIntervalFromScaled (19613053733221747/100000000000000000:ℚ) (906272061281,909578387198), powerIntervalFromScaled (2122552035395041/8000000000000000:ℚ) (1414727496572,1418930033338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764)⟩,⟨powerIntervalFromScaled (3182872654579359/8000000000000000:ℚ) (2570558614007,2575860448878), powerIntervalFromScaled (48435691064498253/100000000000000000:ℚ) (3435222227668,3440793911775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (57037467/40309760:ℚ) (20800919734767,20873248253000), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21194944856772,21270535103355)⟩,⟨powerIntervalFromScaled (1810862022230769/50000000000000000:ℚ) (75151361374,75710907009), powerIntervalFromScaled (117212616624730403/1000000000000000000:ℚ) (424355643787,426394234694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17763787758966,17812226486992), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703)⟩,⟨powerIntervalFromScaled (197265564240469597/1000000000000000000:ℚ) (914012971396,917335704561), powerIntervalFromScaled (13374797856774231/50000000000000000:ℚ) (1431869980229,1436097205217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819)⟩,⟨powerIntervalFromScaled (20369847924305769/50000000000000000:ℚ) (2661902148589,2667251119630), powerIntervalFromScaled (495199670871130403/1000000000000000000:ℚ) (3549167398313,3554747955455)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21194944856772,21270535103355), powerIntervalFromScaled (74022074299/51394944000:ℚ) (21592861623699,21671781338955)⟩,⟨powerIntervalFromScaled (10492611954096963/250000000000000000:ℚ) (93392121204,94056475090), powerIntervalFromScaled (31051212503934343/250000000000000000:ℚ) (462189775899,464349968228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18389004935769,18442171647910)⟩,⟨powerIntervalFromScaled (49689029772190657/250000000000000000:ℚ) (924210686538,927554882308), powerIntervalFromScaled (67506653533928037/250000000000000000:ℚ) (1451880966866,1456136617151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795)⟩,⟨powerIntervalFromScaled (104172273115671963/250000000000000000:ℚ) (2751872502315,2757263249520), powerIntervalFromScaled (126449342499934343/250000000000000000:ℚ) (3661686010679,3667269883166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (74022074299/51394944000:ℚ) (21592861623699,21671781338955), powerIntervalFromScaled (6222643853/4282912000:ℚ) (21994673811043,22076991150396)⟩,⟨powerIntervalFromScaled (47473750135416383/1000000000000000000:ℚ) (111990281353,112755872952), powerIntervalFromScaled (32736852894557749/250000000000000000:ℚ) (499642575878,501918496438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18389004935769,18442171647910), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581)⟩,⟨powerIntervalFromScaled (50150816350817251/250000000000000000:ℚ) (936898405103,940269065512), powerIntervalFromScaled (272911918657583617/1000000000000000000:ℚ) (1474804959000,1479092657966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329)⟩,⟨powerIntervalFromScaled (425734638308616383/1000000000000000000:ℚ) (2840373635107,2845801120071), powerIntervalFromScaled (129037263192882749/250000000000000000:ℚ) (3772676840704,3778258844193)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (21994673811043,22076991150396), powerIntervalFromScaled (75321378173/51394944000:ℚ) (22400385164919,22486168696034)⟩,⟨powerIntervalFromScaled (52726342307739583/1000000000000000000:ℚ) (130723462576,131586245688), powerIntervalFromScaled (137439390510064861/1000000000000000000:ℚ) (536578325759,538964188604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581), powerIntervalFromScaled (371798021/274106368:ℚ) (19025609195804,19083694306475)⟩,⟨powerIntervalFromScaled (202808048445835139/1000000000000000000:ℚ) (952115290025,955517346408), powerIntervalFromScaled (276152797826460417/1000000000000000000:ℚ) (1500691303845,1505014542776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329), powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134)⟩,⟨powerIntervalFromScaled (434532765976439583/1000000000000000000:ℚ) (2927313440188,2932772939422), powerIntervalFromScaled (526253781420064861/1000000000000000000:ℚ) (3882042334692,3887617651067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (22400385164919,22486168696034), powerIntervalFromScaled (7597103011/5139494400:ℚ) (22809999402548,22899318102508)⟩,⟨powerIntervalFromScaled (28863716858720211/500000000000000000:ℚ) (149403104376,150358711805), powerIntervalFromScaled (71839946240255947/500000000000000000:ℚ) (572872009309,575362131575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19025609195804,19083694306475), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458)⟩,⟨powerIntervalFromScaled (102685747912244053/500000000000000000:ℚ) (969906385521,973344680771), powerIntervalFromScaled (139875081597029789/500000000000000000:ℚ) (1529594104159,1533956223588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424)⟩,⟨powerIntervalFromScaled (221541330146320211/500000000000000000:ℚ) (3012603554915,3018090652861), powerIntervalFromScaled (268055317536055947/500000000000000000:ℚ) (3989688446448,3995252616480)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (22809999402548,22899318102508), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23223520212727,23316443465254)⟩,⟨powerIntervalFromScaled (244047842729263/3906250000000000:ℚ) (167866379705,168910227562), powerIntervalFromScaled (149668039070907459/1000000000000000000:ℚ) (608408086784,610996899843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19673620761114,19736816893790)⟩,⟨powerIntervalFromScaled (208294618075492541/1000000000000000000:ℚ) (990322508693,993801779130), powerIntervalFromScaled (8865778476462771/31250000000000000:ℚ) (1561572115886,1565976286708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325)⟩,⟨powerIntervalFromScaled (220402109599361/488281250000000:ℚ) (3096159190513,3101669772311), powerIntervalFromScaled (545718709178007459/1000000000000000000:ℚ) (4095524489539,4101073405352)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23223520212727,23316443465254), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23640951256279,23737548849002)⟩,⟨powerIntervalFromScaled (33486010636237231/500000000000000000:ℚ) (185970810576,187098170843), powerIntervalFromScaled (155402967242010241/1000000000000000000:ℚ) (643079500292,645761557242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19673620761114,19736816893790), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (211578409215589759/1000000000000000000:ℚ) (1013420118448,1016944975275), powerIntervalFromScaled (144008961944412769/500000000000000000:ℚ) (1596688634131,1601137838484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (229717279791337231/500000000000000000:ℚ) (3177898978479,3183429222504), powerIntervalFromScaled (555077114969310241/1000000000000000000:ℚ) (4199463002975,4204992900332)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (858158910583942591/1000000000000000000:ℚ) (7981476175695,7984205995843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2799936224018,2816799474506)⟩,⟨powerIntervalFromScaled (584784029670990937/1000000000000000000:ℚ) (4534890785627,4540333167080), powerIntervalFromScaled (396194569540610959/500000000000000000:ℚ) (7096465168649,7100157818219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407)⟩,⟨powerIntervalFromScaled (694592018580890937/1000000000000000000:ℚ) (5844134598160,5848897741885), powerIntervalFromScaled (440257673425310959/500000000000000000:ℚ) (8289835283884,8292193806558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374)⟩,⟨powerIntervalFromScaled (629293350984190937/1000000000000000000:ℚ) (5052692624158,5057926921112), powerIntervalFromScaled (419971361822160959/500000000000000000:ℚ) (7733018388457,7736034279215)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2799936224018,2816799474506), powerIntervalFromScaled (894817157/1511616000:ℚ) (3290491577634,3307789431584)⟩,⟨powerIntervalFromScaled (130909704929592283/200000000000000000:ℚ) (5354396113727,5359471495044), powerIntervalFromScaled (46994815743608089/62500000000000000:ℚ) (6568749475092,6572937840819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076)⟩,⟨powerIntervalFromScaled (155034119559752283/200000000000000000:ℚ) (6870351332438,6874263934822), powerIntervalFromScaled (53841699338276839/62500000000000000:ℚ) (8026869484066,8029545762204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063)⟩,⟨powerIntervalFromScaled (139065297520012283/200000000000000000:ℚ) (5853245274620,5858002003506), powerIntervalFromScaled (49771999933351839/62500000000000000:ℚ) (7148837769240,7152477903216)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3290491577634,3307789431584), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3551497598166,3568882302313)⟩,⟨powerIntervalFromScaled (673901881784323191/1000000000000000000:ℚ) (5589370043342,5594303724691), powerIntervalFromScaled (722034293816389277/1000000000000000000:ℚ) (6187619783754,6192126477290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2292238627575,2308221431552)⟩,⟨powerIntervalFromScaled (799967968860423191/1000000000000000000:ℚ) (7196733828661,7200325426758), powerIntervalFromScaled (842474520501489277/1000000000000000000:ℚ) (7767399197568,7770376215087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548)⟩,⟨powerIntervalFromScaled (712272579060823191/1000000000000000000:ℚ) (6064713830683,6069315693511), powerIntervalFromScaled (762778835496289277/1000000000000000000:ℚ) (6709086480204,6713149085080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3551497598166,3568882302313), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3823050317926,3840429333470)⟩,⟨powerIntervalFromScaled (666062565885158883/1000000000000000000:ℚ) (5493800168541,5498793325870), powerIntervalFromScaled (28514444054097879/40000000000000000:ℚ) (6072101202385,6076697450850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2292238627575,2308221431552), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496)⟩,⟨powerIntervalFromScaled (797596154382558883/1000000000000000000:ℚ) (7165305875343,7168929375907), powerIntervalFromScaled (33551479936461879/40000000000000000:ℚ) (7717340403695,7720373944213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548), powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242)⟩,⟨powerIntervalFromScaled (701661227507958883/1000000000000000000:ℚ) (5932013263873,5936713639448), powerIntervalFromScaled (30048628420457879/40000000000000000:ℚ) (6559720797426,6563917099536)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3823050317926,3840429333470), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4105193821848,4122470574782)⟩,⟨powerIntervalFromScaled (26197228558324441/40000000000000000:ℚ) (5359004885459,5364077635565), powerIntervalFromScaled (350209724108160369/500000000000000000:ℚ) (5916545955167,5921257522328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496), powerIntervalFromScaled (371798021/685265920:ℚ) (2735455365525,2752232718174)⟩,⟨powerIntervalFromScaled (31678179984756441/40000000000000000:ℚ) (7090728573639,7094426939956), powerIntervalFromScaled (415928419267560369/500000000000000000:ℚ) (7623544299628,7626682421401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242), powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432)⟩,⟨powerIntervalFromScaled (27495598231724441/40000000000000000:ℚ) (5755039275001,5759864011045), powerIntervalFromScaled (368008446643260369/500000000000000000:ℚ) (6365044195537,6369406997619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4105193821848,4122470574782), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4397970888624,4415044876016)⟩,⟨powerIntervalFromScaled (6405313752183507/10000000000000000:ℚ) (5186249394408,5191416618530), powerIntervalFromScaled (342370104401184951/500000000000000000:ℚ) (5722370692464,5727217490447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2735455365525,2752232718174), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984)⟩,⟨powerIntervalFromScaled (7830673168215507/10000000000000000:ℚ) (6973758712657,6977572102526), powerIntervalFromScaled (410857027217334951/500000000000000000:ℚ) (7486933788822,7490221095644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482)⟩,⟨powerIntervalFromScaled (6694813201717507/10000000000000000:ℚ) (5535413366391,5540380933781), powerIntervalFromScaled (358605192161734951/500000000000000000:ℚ) (6126784720935,6131338987722)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4397970888624,4415044876016), powerIntervalFromScaled (9279036929/12848736000:ℚ) (5015590767127,5031942494075)⟩,⟨powerIntervalFromScaled (295758947447315363/500000000000000000:ℚ) (4612069004847,4617485820945), powerIntervalFromScaled (67416390949973667/100000000000000000:ℚ) (5592573592321,5597505236863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946)⟩,⟨powerIntervalFromScaled (372570658953765363/500000000000000000:ℚ) (6481689768371,6485953873820), powerIntervalFromScaled (81669837093213667/100000000000000000:ℚ) (7419672988668,7423032364198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554)⟩,⟨powerIntervalFromScaled (306165093473365363/500000000000000000:ℚ) (4853231539446,4858555996480), powerIntervalFromScaled (70313396792683667/100000000000000000:ℚ) (5950374192804,5955061203739)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (5015590767127,5031942494075), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (313065461643762769/500000000000000000:ℚ) (5015311674342,5020563791604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (389928076175462769/500000000000000000:ℚ) (6931648661302,6935502735362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (323485914248062769/500000000000000000:ℚ) (5263293442344,5268419594425)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9634794567040,9636485536096)⟩,⟨powerIntervalFromScaled (51262951997/312500000000:ℚ) (696455993106,699276090974), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813)⟩,⟨powerIntervalFromScaled (3857337171187/10000000000000:ℚ) (2455926560602,2461162249111), powerIntervalFromScaled (29062007141855559/40000000000000000:ℚ) (6244745157750,6249206353623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632)⟩,⟨powerIntervalFromScaled (64831688273/625000000000:ℚ) (354415474494,356215366735), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9634794567040,9636485536096), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11521192781317,11528927303279)⟩,⟨powerIntervalFromScaled (1379056340122121/40000000000000000:ℚ) (69888302297,70416415395), powerIntervalFromScaled (61314615097927717/200000000000000000:ℚ) (1750593052419,1755226116616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299)⟩,⟨powerIntervalFromScaled (11205609040042121/40000000000000000:ℚ) (1532738677758,1537104977003), powerIntervalFromScaled (105829004744847717/200000000000000000:ℚ) (3913519234922,3919091754790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12519089858094,12532427093013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49241517161387717/200000000000000000:ℚ) (1267122769244,1271099250236)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11521192781317,11528927303279), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236796744746709063/1000000000000000000:ℚ) (1196386030638,1200245092907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781)⟩,⟨powerIntervalFromScaled (89078288421739041/500000000000000000:ℚ) (786559626485,789598855406), powerIntervalFromScaled (482105630729509063/1000000000000000000:ℚ) (3411714114452,3417283260713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12519089858094,12532427093013), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (119226931026510959/500000000000000000:ℚ) (1208746800187,1212626828441)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15825532071973,15859998669957)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (198888264062542591/1000000000000000000:ℚ) (925116518145,928462612074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181)⟩,⟨powerIntervalFromScaled (94928960715057409/1000000000000000000:ℚ) (310995118900,312636467420), powerIntervalFromScaled (455937521135807793/1000000000000000000:ℚ) (3142310479357,3147832559627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (398728622836042591/1000000000000000000:ℚ) (2578843585493,2584149896212)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15825532071973,15859998669957), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17014150832851,17057059568299)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40417256859422319/250000000000000000:ℚ) (681661003035,684443482826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511)⟩,⟨powerIntervalFromScaled (36054723085277681/250000000000000000:ℚ) (576042407701,578541468037), powerIntervalFromScaled (8713910980213049/25000000000000000:ℚ) (2115148847695,2120138341263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373)⟩,⟨powerIntervalFromScaled (3544610505386951/25000000000000000:ℚ) (561767636953,564226242072), powerIntervalFromScaled (97639765411272319/250000000000000000:ℚ) (2501343380868,2506606227013)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17014150832851,17057059568299), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17625461176737,17672867926862)⟩,⟨powerIntervalFromScaled (477661804713741/40000000000000000:ℚ) (14645857373,14791547114), powerIntervalFromScaled (130022091395767147/1000000000000000000:ℚ) (494447358160,496707488317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14527704914542,14553441889320)⟩,⟨powerIntervalFromScaled (181920512358432853/1000000000000000000:ℚ) (811175246946,814271530784), powerIntervalFromScaled (11674983190138259/40000000000000000:ℚ) (1628301378060,1632790118698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701)⟩,⟨powerIntervalFromScaled (9564397705693741/40000000000000000:ℚ) (1213651913292,1217540208124), powerIntervalFromScaled (374070314379667147/1000000000000000000:ℚ) (2347261186444,2352426677850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17625461176737,17672867926862), powerIntervalFromScaled (100510561/75580800:ℚ) (18248133455353,18300225892394)⟩,⟨powerIntervalFromScaled (20289459419737463/1000000000000000000:ℚ) (31991086903,32271054258), powerIntervalFromScaled (142401234481387633/1000000000000000000:ℚ) (565373487213,567842362976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14527704914542,14553441889320), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292)⟩,⟨powerIntervalFromScaled (175608680328812367/1000000000000000000:ℚ) (770035767656,773036042248), powerIntervalFromScaled (289486166799762537/1000000000000000000:ℚ) (1608700221569,1613164559096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937)⟩,⟨powerIntervalFromScaled (262459468900337463/1000000000000000000:ℚ) (1392311132886,1396480909464), powerIntervalFromScaled (402031429335687633/1000000000000000000:ℚ) (2610390657190,2615713642193)⟩⟩])))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18248133455353,18300225892394), powerIntervalFromScaled (69462575543/51394944000:ℚ) (18882188252773,18939156293026)⟩,⟨powerIntervalFromScaled (27274684943174169/1000000000000000000:ℚ) (49478172354,49878176152), powerIntervalFromScaled (153424428478243423/1000000000000000000:ℚ) (631048197189,633698227756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101)⟩,⟨powerIntervalFromScaled (170665234514256577/1000000000000000000:ℚ) (738299830792,741223766977), powerIntervalFromScaled (288471834579825831/1000000000000000000:ℚ) (1600398952516,1604852846029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568)⟩,⟨powerIntervalFromScaled (284862256040074169/1000000000000000000:ℚ) (1570970543686,1575386883511), powerIntervalFromScaled (429061512932443423/1000000000000000000:ℚ) (2873149429297,2878589451059)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (18882188252773,18939156293026), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19527645856216,19589681631343)⟩,⟨powerIntervalFromScaled (6577606209177607/200000000000000000:ℚ) (65194689531,65694261794), powerIntervalFromScaled (20385131515143121/125000000000000000:ℚ) (690454434802,693259331163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813)⟩,⟨powerIntervalFromScaled (20887576528981879/125000000000000000:ℚ) (715683802888,718552077135), powerIntervalFromScaled (57768120085642393/200000000000000000:ℚ) (1603415325059,1607873021083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153)⟩,⟨powerIntervalFromScaled (61262026922797607/200000000000000000:ℚ) (1748380472637,1753011043698), powerIntervalFromScaled (56893882225268121/125000000000000000:ℚ) (3134324603319,3139844767929)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19527645856216,19589681631343), powerIntervalFromScaled (5690853331/4111595520:ℚ) (19854656970992,19919299347587)⟩,⟨powerIntervalFromScaled (8449127308334171/125000000000000000:ℚ) (188518055014,189656943428), powerIntervalFromScaled (138108441756564279/1000000000000000000:ℚ) (540432749768,542829858012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16547432283532,16586977306959)⟩,⟨powerIntervalFromScaled (195123762306235721/1000000000000000000:ℚ) (899423573760,902715300202), powerIntervalFromScaled (32516096975903329/125000000000000000:ℚ) (1374125819590,1378268617048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258)⟩,⟨powerIntervalFromScaled (44658453459484171/125000000000000000:ℚ) (2193523659793,2198576704235), powerIntervalFromScaled (438555012523664279/1000000000000000000:ℚ) (2967339547333,2972812461383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (19854656970992,19919299347587), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20184526264994,20251824094148)⟩,⟨powerIntervalFromScaled (69821782643605501/1000000000000000000:ℚ) (197751295303,198931536423), powerIntervalFromScaled (141438039401894967/1000000000000000000:ℚ) (559745975795,562198807171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16547432283532,16586977306959), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512)⟩,⟨powerIntervalFromScaled (194847701261705033/1000000000000000000:ℚ) (897548615935,900836331584), powerIntervalFromScaled (260900686102394499/1000000000000000000:ℚ) (1380140159797,1384291920151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779)⟩,⟨powerIntervalFromScaled (367779692846905501/1000000000000000000:ℚ) (2289312928128,2294437885576), powerIntervalFromScaled (450368091864994967/1000000000000000000:ℚ) (3085898579131,3091406463260)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20184526264994,20251824094148), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20517256194554,20587258596565)⟩,⟨powerIntervalFromScaled (71703490360554443/1000000000000000000:ℚ) (205656449112,206871571662), powerIntervalFromScaled (28883906942934139/200000000000000000:ℚ) (577224022741,579726407520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17149937148539,17193836069297)⟩,⟨powerIntervalFromScaled (38984543602425861/200000000000000000:ℚ) (898057991953,901346797816), powerIntervalFromScaled (262022355007945557/1000000000000000000:ℚ) (1388894682549,1393059418263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656)⟩,⟨powerIntervalFromScaled (378049562519354443/1000000000000000000:ℚ) (2384157118339,2389347283082), powerIntervalFromScaled (92388023844754139/200000000000000000:ℚ) (3203476558603,3209012296127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20517256194554,20587258596565), powerIntervalFromScaled (18202189433/12848736000:ℚ) (20852849199054,20925605561781)⟩,⟨powerIntervalFromScaled (36618554249939277/500000000000000000:ℚ) (212172502673,213416028370), powerIntervalFromScaled (147051763219176379/1000000000000000000:ℚ) (592797505146,595343364554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17149937148539,17193836069297), powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296)⟩,⟨powerIntervalFromScaled (195349955929323621/1000000000000000000:ℚ) (900960778289,904255788592), powerIntervalFromScaled (131747398050810723/500000000000000000:ℚ) (1400413932565,1404595613711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656), powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639)⟩,⟨powerIntervalFromScaled (194038161930889277/500000000000000000:ℚ) (2477942082700,2483191093443), powerIntervalFromScaled (473270062704976379/1000000000000000000:ℚ) (3319955573108,3325512446274)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (20852849199054,20925605561781), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21191307701174,21266867678413)⟩,⟨powerIntervalFromScaled (595372982227359/8000000000000000:ℚ) (217249802114,218515247693), powerIntervalFromScaled (14933358180988253/100000000000000000:ℚ) (606405209485,608988545880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17763787758966,17812226486992)⟩,⟨powerIntervalFromScaled (19613053733221747/100000000000000000:ℚ) (906272061281,909578387198), powerIntervalFromScaled (2122552035395041/8000000000000000:ℚ) (1414727496572,1418930033338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764)⟩,⟨powerIntervalFromScaled (3182872654579359/8000000000000000:ℚ) (2570558614007,2575860448878), powerIntervalFromScaled (48435691064498253/100000000000000000:ℚ) (3435222227668,3440793911775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21191307701174,21266867678413), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21532634107135,21611047617019)⟩,⟨powerIntervalFromScaled (3762801854265769/50000000000000000:ℚ) (220849532798,222130409493), powerIntervalFromScaled (151263867991130403/1000000000000000000:ℚ) (617993791832,620608677760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17763787758966,17812226486992), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703)⟩,⟨powerIntervalFromScaled (197265564240469597/1000000000000000000:ℚ) (914012971396,917335704561), powerIntervalFromScaled (13374797856774231/50000000000000000:ℚ) (1431869980229,1436097205217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819)⟩,⟨powerIntervalFromScaled (20369847924305769/50000000000000000:ℚ) (2661902148589,2667251119630), powerIntervalFromScaled (495199670871130403/1000000000000000000:ℚ) (3549167398313,3554747955455)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21532634107135,21611047617019), powerIntervalFromScaled (148963697653/102789888000:ℚ) (21876830806934,21958148030347)⟩,⟨powerIntervalFromScaled (18934843213171963/250000000000000000:ℚ) (222943364305,224233175510), powerIntervalFromScaled (38210379788734343/250000000000000000:ℚ) (627517540314,630158106640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18389004935769,18442171647910)⟩,⟨powerIntervalFromScaled (49689029772190657/250000000000000000:ℚ) (924210686538,927554882308), powerIntervalFromScaled (67506653533928037/250000000000000000:ℚ) (1451880966866,1456136617151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795)⟩,⟨powerIntervalFromScaled (104172273115671963/250000000000000000:ℚ) (2751872502315,2757263249520), powerIntervalFromScaled (126449342499934343/250000000000000000:ℚ) (3661686010679,3667269883166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (21876830806934,21958148030347), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22223900174572,22308171553596)⟩,⟨powerIntervalFromScaled (75870668458916383/1000000000000000000:ℚ) (223513238884,224805476581), powerIntervalFromScaled (38516362974557749/250000000000000000:ℚ) (634938194515,637598617792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18389004935769,18442171647910), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581)⟩,⟨powerIntervalFromScaled (50150816350817251/250000000000000000:ℚ) (936898405103,940269065512), powerIntervalFromScaled (272911918657583617/1000000000000000000:ℚ) (1474804959000,1479092657966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329)⟩,⟨powerIntervalFromScaled (425734638308616383/1000000000000000000:ℚ) (2840373635107,2845801120071), powerIntervalFromScaled (129037263192882749/250000000000000000:ℚ) (3772676840704,3778258844193)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22223900174572,22308171553596), powerIntervalFromScaled (151194485779/102789888000:ℚ) (22573844568284,22661120804654)⟩,⟨powerIntervalFromScaled (75648978660639583/1000000000000000000:ℚ) (222551289950,223839430436), powerIntervalFromScaled (154934601372064861/1000000000000000000:ℚ) (640224815974,642899305196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581), powerIntervalFromScaled (371798021/274106368:ℚ) (19025609195804,19083694306475)⟩,⟨powerIntervalFromScaled (202808048445835139/1000000000000000000:ℚ) (952115290025,955517346408), powerIntervalFromScaled (276152797826460417/1000000000000000000:ℚ) (1500691303845,1505014542776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329), powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134)⟩,⟨powerIntervalFromScaled (434532765976439583/1000000000000000000:ℚ) (2927313440188,2932772939422), powerIntervalFromScaled (526253781420064861/1000000000000000000:ℚ) (3882042334692,3887617651067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (22573844568284,22661120804654), powerIntervalFromScaled (76154939921/51394944000:ℚ) (22926666330756,23016998384346)⟩,⟨powerIntervalFromScaled (37536687026970211/500000000000000000:ℚ) (220059884393,221337383773), powerIntervalFromScaled (77723960332155947/500000000000000000:ℚ) (643353705576,646036488425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19025609195804,19083694306475), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458)⟩,⟨powerIntervalFromScaled (102685747912244053/500000000000000000:ℚ) (969906385521,973344680771), powerIntervalFromScaled (139875081597029789/500000000000000000:ℚ) (1529594104159,1533956223588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424)⟩,⟨powerIntervalFromScaled (221541330146320211/500000000000000000:ℚ) (3012603554915,3018090652861), powerIntervalFromScaled (268055317536055947/500000000000000000:ℚ) (3989688446448,3995252616480)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (22926666330756,23016998384346), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23282367789343,23375806876663)⟩,⟨powerIntervalFromScaled (289620861560513/3906250000000000:ℚ) (216051788787,217312078716), powerIntervalFromScaled (155604380211807459/1000000000000000000:ℚ) (644308364959,646993673675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19673620761114,19736816893790)⟩,⟨powerIntervalFromScaled (208294618075492541/1000000000000000000:ℚ) (990322508693,993801779130), powerIntervalFromScaled (8865778476462771/31250000000000000:ℚ) (1561572115886,1565976286708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325)⟩,⟨powerIntervalFromScaled (220402109599361/488281250000000:ℚ) (3096159190513,3101669772311), powerIntervalFromScaled (545718709178007459/1000000000000000000:ℚ) (4095524489539,4101073405352)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23282367789343,23375806876663), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23640951256279,23737548849002)⟩,⟨powerIntervalFromScaled (36428389467037231/500000000000000000:ℚ) (210550465991,211786950180), powerIntervalFromScaled (155402967242010241/1000000000000000000:ℚ) (643079500292,645761557242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19673620761114,19736816893790), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (211578409215589759/1000000000000000000:ℚ) (1013420118448,1016944975275), powerIntervalFromScaled (144008961944412769/500000000000000000:ℚ) (1596688634131,1601137838484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (229717279791337231/500000000000000000:ℚ) (3177898978479,3183429222504), powerIntervalFromScaled (555077114969310241/1000000000000000000:ℚ) (4199463002975,4204992900332)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T10Pack4Fast.wy smallRowParametersB1T10Pack4Fast.wz smallRowParametersB1T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7919735273129/8000000000000:ℚ),(6828423273129/8000000000000:ℚ),(-459793/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (878599358758542591/1000000000000000000:ℚ) (8263261363499,8265652577604)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437), powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586)⟩,⟨powerIntervalFromScaled (800042487562990937/1000000000000000000:ℚ) (7197721962217,7201312553884), powerIntervalFromScaled (480864036589110959/500000000000000000:ℚ) (9441047985881,9441871644901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407)⟩,⟨powerIntervalFromScaled (694592018580890937/1000000000000000000:ℚ) (5844134598160,5848897741885), powerIntervalFromScaled (440257673425310959/500000000000000000:ℚ) (8289835283884,8292193806558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (837540147/2141456000:ℚ) (1366685334559,1379575805913)⟩,⟨powerIntervalFromScaled (728506396530290937/1000000000000000000:ℚ) (6269543414928,6273984613218), powerIntervalFromScaled (457117066524710959/500000000000000000:ℚ) (8761959434638,8763716009774)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586), powerIntervalFromScaled (1401204777/4282912000:ℚ) (936044317649,946561391916)⟩,⟨powerIntervalFromScaled (178134265722952283/200000000000000000:ℚ) (8431151445030,8433333961705), powerIntervalFromScaled (60396084999376839/62500000000000000:ℚ) (9507816562703,9508544412345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076)⟩,⟨powerIntervalFromScaled (155034119559752283/200000000000000000:ℚ) (6870351332438,6874263934822), powerIntervalFromScaled (53841699338276839/62500000000000000:ℚ) (8026869484066,8029545762204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1366685334559,1379575805913), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1768504568910,1783015890017)⟩,⟨powerIntervalFromScaled (161405175760932283/200000000000000000:ℚ) (7290516483371,7294011650270), powerIntervalFromScaled (55952633802726839/62500000000000000:ℚ) (8495002499862,8497104311043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (936044317649,946561391916), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345)⟩,⟨powerIntervalFromScaled (902605310681123191/1000000000000000000:ℚ) (8598185974207,8600155830792), powerIntervalFromScaled (38976257176165879/40000000000000000:ℚ) (9625065968694,9625623856196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496)⟩,⟨powerIntervalFromScaled (778280767166023191/1000000000000000000:ℚ) (6911019635866,6914893499129), powerIntervalFromScaled (34376077203629879/40000000000000000:ℚ) (7998522093384,8001231853384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1768504568910,1783015890017), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2225348291320,2241177758275)⟩,⟨powerIntervalFromScaled (806672336188123191/1000000000000000000:ℚ) (7285809469804,7289309520414), powerIntervalFromScaled (35646416171121879/40000000000000000:ℚ) (8437976087524,8440150012956)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599)⟩,⟨powerIntervalFromScaled (36003427199056441/40000000000000000:ℚ) (8562832161547,8564847442188), powerIntervalFromScaled (484158366501634951/500000000000000000:ℚ) (9536535494065,9537221914851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984)⟩,⟨powerIntervalFromScaled (30728369017516441/40000000000000000:ℚ) (6779605268378,6783602993792), powerIntervalFromScaled (422195974756684951/500000000000000000:ℚ) (7793469744833,7796417131498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2225348291320,2241177758275), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2737938103194,2754718895029)⟩,⟨powerIntervalFromScaled (31668235277336441/40000000000000000:ℚ) (7087447860386,7091149492906), powerIntervalFromScaled (436362380927584951/500000000000000000:ℚ) (8181954511685,8184444944280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410)⟩,⟨powerIntervalFromScaled (441629556880565363/500000000000000000:ℚ) (8327937875311,8330249298840), powerIntervalFromScaled (94827980212503667/100000000000000000:ℚ) (9247108041609,9248205920138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946)⟩,⟨powerIntervalFromScaled (372570658953765363/500000000000000000:ℚ) (6481689768371,6485953873820), powerIntervalFromScaled (81669837093213667/100000000000000000:ℚ) (7419672988668,7423032364198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2737938103194,2754718895029), powerIntervalFromScaled (762384863/1284873600:ℚ) (3306932886840,3324239016886)⟩,⟨powerIntervalFromScaled (381144121306765363/500000000000000000:ℚ) (6702727349815,6706795750254), powerIntervalFromScaled (84016718804273667/100000000000000000:ℚ) (7736064545387,7739077001292)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (458894169442962769/500000000000000000:ℚ) (8812212660933,8813902857775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (389928076175462769/500000000000000000:ℚ) (6931648661302,6935502735362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3306932886840,3324239016886), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (398498355658112769/500000000000000000:ℚ) (7157369902097,7161001425462)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708)⟩,⟨powerIntervalFromScaled (1707480747823/2500000000000:ℚ) (5700853570769,5705714745510), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5925951817620,5940595907412)⟩,⟨powerIntervalFromScaled (1334076023147/2500000000000:ℚ) (3962512983117,3968080387440), powerIntervalFromScaled (170013856782295793/250000000000000000:ℚ) (5664758828669,5669643843591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (5111228189/6424368000:ℚ) (6158473875229,6172571863342)⟩,⟨powerIntervalFromScaled (2552164068329/5000000000000:ℚ) (3711255495823,3716839155089), powerIntervalFromScaled (170013856782295793/250000000000000000:ℚ) (5664758828669,5669643843591)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708), powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553)⟩,⟨powerIntervalFromScaled (54586813598256333/100000000000000000:ℚ) (4097177498866,4102726143252), powerIntervalFromScaled (29808365819487559/40000000000000000:ℚ) (6482559415798,6486822773399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5925951817620,5940595907412), powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813)⟩,⟨powerIntervalFromScaled (39946271875656333/100000000000000000:ℚ) (2585844708432,2591154769924), powerIntervalFromScaled (23824281872067559/40000000000000000:ℚ) (4659139534414,4664539794903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5111228189/6424368000:ℚ) (6158473875229,6172571863342), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283)⟩,⟨powerIntervalFromScaled (34689086130956333/100000000000000000:ℚ) (2100268323028,2105245257540), powerIntervalFromScaled (22894193641631559/40000000000000000:ℚ) (4393542384798,4399026399271)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563)⟩,⟨powerIntervalFromScaled (16706268038986121/40000000000000000:ℚ) (2761296444350,2766691306589), powerIntervalFromScaled (135192538505207717/200000000000000000:ℚ) (5614581426140,5619499003056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299)⟩,⟨powerIntervalFromScaled (11205609040042121/40000000000000000:ℚ) (1532738677758,1537104977003), powerIntervalFromScaled (105829004744847717/200000000000000000:ℚ) (3913519234922,3919091754790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283), powerIntervalFromScaled (2136844021/2141456000:ℚ) (9954397361212,9954611979096)⟩,⟨powerIntervalFromScaled (7676317636854121/40000000000000000:ℚ) (877660532965,880905336288), powerIntervalFromScaled (95278003838747717/200000000000000000:ℚ) (3352264820305,3357826448392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (150583048209889041/500000000000000000:ℚ) (1705276249110,1709857395408), powerIntervalFromScaled (620157795049609063/1000000000000000000:ℚ) (4944951320345,4950235831638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781)⟩,⟨powerIntervalFromScaled (89078288421739041/500000000000000000:ℚ) (786559626485,789598855406), powerIntervalFromScaled (482105630729509063/1000000000000000000:ℚ) (3411714114452,3417283260713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2136844021/2141456000:ℚ) (9954397361212,9954611979096), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (23587108260689041/500000000000000000:ℚ) (110950361759,111710424883), powerIntervalFromScaled (393476286757209063/1000000000000000000:ℚ) (2528930191188,2534208920838)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725)⟩,⟨powerIntervalFromScaled (196946487660657409/1000000000000000000:ℚ) (911834723011,915152849380), powerIntervalFromScaled (578652953130307793/1000000000000000000:ℚ) (4464986519307,4470450338624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181)⟩,⟨powerIntervalFromScaled (94928960715057409/1000000000000000000:ℚ) (310995118900,312636467420), powerIntervalFromScaled (455937521135807793/1000000000000000000:ℚ) (3142310479357,3147832559627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (453519761/377904000:ℚ) (14694102754036,14720929056756)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (325661783175407793/1000000000000000000:ℚ) (1913597462315,1918402862526)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13090805698402,13107525759063)⟩,⟨powerIntervalFromScaled (58321088371477681/250000000000000000:ℚ) (1170321901235,1174136115888), powerIntervalFromScaled (11249736495548049/25000000000000000:ℚ) (3082075416337,3087582282072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511)⟩,⟨powerIntervalFromScaled (36054723085277681/250000000000000000:ℚ) (576042407701,578541468037), powerIntervalFromScaled (8713910980213049/25000000000000000:ℚ) (2115148847695,2120138341263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14694102754036,14720929056756), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16030958299014,16066854336844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4244183761913049/25000000000000000:ℚ) (732581837825,735491801830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13090805698402,13107525759063), powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658)⟩,⟨powerIntervalFromScaled (199760998824632853/1000000000000000000:ℚ) (931106127470,934464738686), powerIntervalFromScaled (433176088413762537/1000000000000000000:ℚ) (2913852367591,2919307169296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292)⟩,⟨powerIntervalFromScaled (125252026861232853/1000000000000000000:ℚ) (467944775128,470123041520), powerIntervalFromScaled (344657699840162537/1000000000000000000:ℚ) (2080370012397,2085329902583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16030958299014,16066854336844), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (139160828352562537/1000000000000000000:ℚ) (546513499447,548928263558)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965)⟩,⟨powerIntervalFromScaled (170040408027856577/1000000000000000000:ℚ) (734319236763,737233453335), powerIntervalFromScaled (84057149893422393/200000000000000000:ℚ) (2786954085715,2792359904721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813)⟩,⟨powerIntervalFromScaled (111704702043056577/1000000000000000000:ℚ) (395294239033,397235959365), powerIntervalFromScaled (69252793643822393/200000000000000000:ℚ) (2094676321790,2099648495381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211), powerIntervalFromScaled (3473725537/2569747200:ℚ) (18889034536624,18946055782952)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (154114377470843423/1000000000000000000:ℚ) (635235410881,637896626723)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219)⟩,⟨powerIntervalFromScaled (144196537980235721/1000000000000000000:ℚ) (575910807504,578409497358), powerIntervalFromScaled (205688879996910723/500000000000000000:ℚ) (2700328175686,2705695544809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813), powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296)⟩,⟨powerIntervalFromScaled (103662655972535721/1000000000000000000:ℚ) (354072853730,355871528023), powerIntervalFromScaled (176722859803910723/500000000000000000:ℚ) (2159024984140,2164050587949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (18889034536624,18946055782952), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20410782452320,20479916564510)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (194170163448864279/1000000000000000000:ℚ) (892952235759,896230093904)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054)⟩,⟨powerIntervalFromScaled (19579657962601747/100000000000000000:ℚ) (903998495862,907299983787), powerIntervalFromScaled (16928448529519231/50000000000000000:ℚ) (2026427693046,2031339916486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703)⟩,⟨powerIntervalFromScaled (16477785656111747/100000000000000000:ℚ) (701069160241,703900889431), powerIntervalFromScaled (14916522016474231/50000000000000000:ℚ) (1681663395564,1686216767777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20410782452320,20479916564510), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21194944856772,21270535103355)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14970032430408253/100000000000000000:ℚ) (608601537334,611190878833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454)⟩,⟨powerIntervalFromScaled (46979271608590657/250000000000000000:ℚ) (850892028955,854077989665), powerIntervalFromScaled (335102157934083617/1000000000000000000:ℚ) (1995918179112,2000802480997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581)⟩,⟨powerIntervalFromScaled (41706211455415657/250000000000000000:ℚ) (713943629486,716807576275), powerIntervalFromScaled (304314988509383617/1000000000000000000:ℚ) (1731621182937,1736232731177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21194944856772,21270535103355), powerIntervalFromScaled (6222643853/4282912000:ℚ) (21994673811043,22076991150396)⟩,⟨powerIntervalFromScaled (7682073442716383/1000000000000000000:ℚ) (7644261624,7727920251), powerIntervalFromScaled (41181457789959343/250000000000000000:ℚ) (700742930996,703573839175)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364)⟩,⟨powerIntervalFromScaled (181050158656935139/1000000000000000000:ℚ) (805461596381,808544739409), powerIntervalFromScaled (166326966594829789/500000000000000000:ℚ) (1974462551080,1979326793912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458)⟩,⟨powerIntervalFromScaled (170297057147535139/1000000000000000000:ℚ) (735953438781,738871649624), powerIntervalFromScaled (155861420902179789/500000000000000000:ℚ) (1794107842959,1798789083379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (21994673811043,22076991150396), powerIntervalFromScaled (7597103011/5139494400:ℚ) (22809999402548,22899318102508)⟩,⟨powerIntervalFromScaled (8578149164920211/500000000000000000:ℚ) (24983743830,25211839171), powerIntervalFromScaled (178754331157464861/1000000000000000000:ℚ) (790452545786,793500874879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (165615156353062769/500000000000000000:ℚ) (1962020630672,1966873079549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (160280609365462769/500000000000000000:ℚ) (1869586521860,1874347547688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (22809999402548,22899318102508), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23640951256279,23737548849002)⟩,⟨powerIntervalFromScaled (12809970127287231/500000000000000000:ℚ) (45117988581,45489106981), powerIntervalFromScaled (191778577445707459/1000000000000000000:ℚ) (876788658726,880031565253)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (824323071453442591/1000000000000000000:ℚ) (7521998040755,7525247413318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (858158910583942591/1000000000000000000:ℚ) (7981476175695,7984205995843)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223)⟩,⟨powerIntervalFromScaled (536232399599290937/1000000000000000000:ℚ) (3991024139459,3996588143270), powerIntervalFromScaled (368871257972660959/500000000000000000:ℚ) (6387052091695,6391396518522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407)⟩,⟨powerIntervalFromScaled (694592018580890937/1000000000000000000:ℚ) (5844134598160,5848897741885), powerIntervalFromScaled (440257673425310959/500000000000000000:ℚ) (8289835283884,8292193806558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2799936224018,2816799474506)⟩,⟨powerIntervalFromScaled (584784029670990937/1000000000000000000:ℚ) (4534890785627,4540333167080), powerIntervalFromScaled (396194569540610959/500000000000000000:ℚ) (7096465168649,7100157818219)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657)⟩,⟨powerIntervalFromScaled (122187946468132283/200000000000000000:ℚ) (4836996765628,4842328020882), powerIntervalFromScaled (43963037387458089/62500000000000000:ℚ) (5953800077417,5958484585189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076)⟩,⟨powerIntervalFromScaled (155034119559752283/200000000000000000:ℚ) (6870351332438,6874263934822), powerIntervalFromScaled (53841699338276839/62500000000000000:ℚ) (8026869484066,8029545762204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2799936224018,2816799474506), powerIntervalFromScaled (894817157/1511616000:ℚ) (3290491577634,3307789431584)⟩,⟨powerIntervalFromScaled (130909704929592283/200000000000000000:ℚ) (5354396113727,5359471495044), powerIntervalFromScaled (46994815743608089/62500000000000000:ℚ) (6568749475092,6572937840819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (609322605185623191/1000000000000000000:ℚ) (4818137407326,4823476456088), powerIntervalFromScaled (27814492270529879/40000000000000000:ℚ) (5853689707950,5858446123359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496)⟩,⟨powerIntervalFromScaled (778280767166023191/1000000000000000000:ℚ) (6911019635866,6914893499129), powerIntervalFromScaled (34376077203629879/40000000000000000:ℚ) (7998522093384,8001231853384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3290491577634,3307789431584), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3823050317926,3840429333470)⟩,⟨powerIntervalFromScaled (646747178668623191/1000000000000000000:ℚ) (5260599920524,5265727537503), powerIntervalFromScaled (29558468136225879/40000000000000000:ℚ) (6402615834951,6406947197604)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469)⟩,⟨powerIntervalFromScaled (23827550467576441/40000000000000000:ℚ) (4660081725802,4665481647520), powerIntervalFromScaled (337757200075534951/500000000000000000:ℚ) (5609094038021,5614015134787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984)⟩,⟨powerIntervalFromScaled (30728369017516441/40000000000000000:ℚ) (6779605268378,6783602993792), powerIntervalFromScaled (422195974756684951/500000000000000000:ℚ) (7793469744833,7796417131498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3823050317926,3840429333470), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4397970888624,4415044876016)⟩,⟨powerIntervalFromScaled (25026931353388441/40000000000000000:ℚ) (5009909620235,5015164277916), powerIntervalFromScaled (356477279597284951/500000000000000000:ℚ) (6073274589348,6077869944792)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469), powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067)⟩,⟨powerIntervalFromScaled (285121321297715363/500000000000000000:ℚ) (4369665266461,4375155638951), powerIntervalFromScaled (64414906277763667/100000000000000000:ℚ) (5229481089733,5234625479112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946)⟩,⟨powerIntervalFromScaled (372570658953765363/500000000000000000:ℚ) (6481689768371,6485953873820), powerIntervalFromScaled (81669837093213667/100000000000000000:ℚ) (7419672988668,7423032364198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4397970888624,4415044876016), powerIntervalFromScaled (9279036929/12848736000:ℚ) (5015590767127,5031942494075)⟩,⟨powerIntervalFromScaled (295758947447315363/500000000000000000:ℚ) (4612069004847,4617485820945), powerIntervalFromScaled (67416390949973667/100000000000000000:ℚ) (5592573592321,5597505236863)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (302411099210912769/500000000000000000:ℚ) (4765777384305,4771137482438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (389928076175462769/500000000000000000:ℚ) (6931648661302,6935502735362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (5015590767127,5031942494075), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (313065461643762769/500000000000000000:ℚ) (5015311674342,5020563791604)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445)⟩,⟨powerIntervalFromScaled (722778600711/2000000000000:ℚ) (2230924672476,2236006536046), powerIntervalFromScaled (125922172679895793/250000000000000000:ℚ) (3639207712704,3644791347290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5925951817620,5940595907412)⟩,⟨powerIntervalFromScaled (1334076023147/2500000000000:ℚ) (3962512983117,3968080387440), powerIntervalFromScaled (170013856782295793/250000000000000000:ℚ) (5664758828669,5669643843591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (2301965011/2569747200:ℚ) (7919205838295,7927925278984)⟩,⟨powerIntervalFromScaled (418621840127/1250000000000:ℚ) (1994121508955,1999004144602), powerIntervalFromScaled (125922172679895793/250000000000000000:ℚ) (3639207712704,3644791347290)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445), powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488)⟩,⟨powerIntervalFromScaled (23605120458906333/100000000000000000:ℚ) (1190838237439,1194687826734), powerIntervalFromScaled (16914704909707559/40000000000000000:ℚ) (2812225472692,2817641733133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5925951817620,5940595907412), powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813)⟩,⟨powerIntervalFromScaled (39946271875656333/100000000000000000:ℚ) (2585844708432,2591154769924), powerIntervalFromScaled (23824281872067559/40000000000000000:ℚ) (4659139534414,4664539794903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2301965011/2569747200:ℚ) (7919205838295,7927925278984), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9634794567040,9636485536096)⟩,⟨powerIntervalFromScaled (17777044802826333/100000000000000000:ℚ) (784048221539,787081564210), powerIntervalFromScaled (15851265789367559/40000000000000000:ℚ) (2555550721589,2560844345362)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886)⟩,⟨powerIntervalFromScaled (5216518113694121/40000000000000000:ℚ) (496639722749,498906526481), powerIntervalFromScaled (73022240910647717/200000000000000000:ℚ) (2264872300846,2269979498125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299)⟩,⟨powerIntervalFromScaled (11205609040042121/40000000000000000:ℚ) (1532738677758,1537104977003), powerIntervalFromScaled (105829004744847717/200000000000000000:ℚ) (3913519234922,3919091754790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9634794567040,9636485536096), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11521192781317,11528927303279)⟩,⟨powerIntervalFromScaled (1379056340122121/40000000000000000:ℚ) (69888302297,70416415395), powerIntervalFromScaled (61314615097927717/200000000000000000:ℚ) (1750593052419,1755226116616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (23587108260689041/500000000000000000:ℚ) (110950361759,111710424883), powerIntervalFromScaled (332235971771809063/1000000000000000000:ℚ) (1970807099691,1975667889826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781)⟩,⟨powerIntervalFromScaled (89078288421739041/500000000000000000:ℚ) (786559626485,789598855406), powerIntervalFromScaled (482105630729509063/1000000000000000000:ℚ) (3411714114452,3417283260713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11521192781317,11528927303279), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236796744746709063/1000000000000000000:ℚ) (1196386030638,1200245092907)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785)⟩,⟨powerIntervalFromScaled (78629898654657409/1000000000000000000:ℚ) (235596900060,236940077025), powerIntervalFromScaled (242278938042788269/1000000000000000000:ℚ) (1237434260353,1241362210700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781), powerIntervalFromScaled (371798021/342632960:ℚ) (11881149051529,11890858842408)⟩,⟨powerIntervalFromScaled (198025718692357409/1000000000000000000:ℚ) (919209065182,922542755786), powerIntervalFromScaled (372554676003188269/1000000000000000000:ℚ) (2333256795581,2338412692145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14682106194872,14708853659900)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104245853474388269/1000000000000000000:ℚ) (357012817074,358821925986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820)⟩,⟨powerIntervalFromScaled (62051831282868637/1000000000000000000:ℚ) (166188277459,167224238534), powerIntervalFromScaled (239175097187207793/1000000000000000000:ℚ) (1214139382513,1218028497229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11881149051529,11890858842408), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181)⟩,⟨powerIntervalFromScaled (168511385246768637/1000000000000000000:ℚ) (724607502441,727497867365), powerIntervalFromScaled (357883475754007793/1000000000000000000:ℚ) (2199099078535,2204156480079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14682106194872,14708853659900), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15825532071973,15859998669957)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (125305839530831363/1000000000000000000:ℚ) (468241133037,470420327239)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224)⟩,⟨powerIntervalFromScaled (13013668542452681/250000000000000000:ℚ) (128276413633,129126746903), powerIntervalFromScaled (6068677725200549/25000000000000000:ℚ) (1240960303627,1244894073986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511)⟩,⟨powerIntervalFromScaled (36054723085277681/250000000000000000:ℚ) (576042407701,578541468037), powerIntervalFromScaled (8713910980213049/25000000000000000:ℚ) (2115148847695,2120138341263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15825532071973,15859998669957), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17014150832851,17057059568299)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40417256859422319/250000000000000000:ℚ) (681661003035,684443482826)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987)⟩,⟨powerIntervalFromScaled (97416426191732853/1000000000000000000:ℚ) (323080657116,324767009850), powerIntervalFromScaled (8012177263594259/40000000000000000:ℚ) (934841999411,938208388299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14527704914542,14553441889320)⟩,⟨powerIntervalFromScaled (181920512358432853/1000000000000000000:ℚ) (811175246946,814271530784), powerIntervalFromScaled (11674983190138259/40000000000000000:ℚ) (1628301378060,1632790118698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17014150832851,17057059568299), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17625461176737,17672867926862)⟩,⟨powerIntervalFromScaled (477661804713741/40000000000000000:ℚ) (14645857373,14791547114), powerIntervalFromScaled (130022091395767147/1000000000000000000:ℚ) (494447358160,496707488317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585)⟩,⟨powerIntervalFromScaled (99107823399512367/1000000000000000000:ℚ) (331382606815,333099474020), powerIntervalFromScaled (205540700970262537/1000000000000000000:ℚ) (971084441484,974525118720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14527704914542,14553441889320), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292)⟩,⟨powerIntervalFromScaled (175608680328812367/1000000000000000000:ℚ) (770035767656,773036042248), powerIntervalFromScaled (289486166799762537/1000000000000000000:ℚ) (1608700221569,1613164559096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17625461176737,17672867926862), powerIntervalFromScaled (100510561/75580800:ℚ) (18248133455353,18300225892394)⟩,⟨powerIntervalFromScaled (20289459419737463/1000000000000000000:ℚ) (31991086903,32271054258), powerIntervalFromScaled (142401234481387633/1000000000000000000:ℚ) (565373487213,567842362976)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142)⟩,⟨powerIntervalFromScaled (102511767910156577/1000000000000000000:ℚ) (348294089130,350072144643), powerIntervalFromScaled (212489092138425831/1000000000000000000:ℚ) (1019855965354,1023393380928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101)⟩,⟨powerIntervalFromScaled (170665234514256577/1000000000000000000:ℚ) (738299830792,741223766977), powerIntervalFromScaled (288471834579825831/1000000000000000000:ℚ) (1600398952516,1604852846029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18248133455353,18300225892394), powerIntervalFromScaled (69462575543/51394944000:ℚ) (18882188252773,18939156293026)⟩,⟨powerIntervalFromScaled (27274684943174169/1000000000000000000:ℚ) (49478172354,49878176152), powerIntervalFromScaled (153424428478243423/1000000000000000000:ℚ) (631048197189,633698227756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142), powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270)⟩,⟨powerIntervalFromScaled (13454967535769379/125000000000000000:ℚ) (374275933704,376145579712), powerIntervalFromScaled (44231916578842393/200000000000000000:ℚ) (1081782054447,1085437212554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813)⟩,⟨powerIntervalFromScaled (20887576528981879/125000000000000000:ℚ) (715683802888,718552077135), powerIntervalFromScaled (57768120085642393/200000000000000000:ℚ) (1603415325059,1607873021083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (18882188252773,18939156293026), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19527645856216,19589681631343)⟩,⟨powerIntervalFromScaled (6577606209177607/200000000000000000:ℚ) (65194689531,65694261794), powerIntervalFromScaled (20385131515143121/125000000000000000:ℚ) (690454434802,693259331163)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17093339757839,17136825331159)⟩,⟨powerIntervalFromScaled (140138959886235721/1000000000000000000:ℚ) (552184777615,554615915888), powerIntervalFromScaled (25136178293828329/125000000000000000:ℚ) (940246993264,943624594614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16547432283532,16586977306959)⟩,⟨powerIntervalFromScaled (195123762306235721/1000000000000000000:ℚ) (899423573760,902715300202), powerIntervalFromScaled (32516096975903329/125000000000000000:ℚ) (1374125819590,1378268617048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19527645856216,19589681631343), powerIntervalFromScaled (5690853331/4111595520:ℚ) (19854656970992,19919299347587)⟩,⟨powerIntervalFromScaled (8449127308334171/125000000000000000:ℚ) (188518055014,189656943428), powerIntervalFromScaled (138108441756564279/1000000000000000000:ℚ) (540432749768,542829858012)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17093339757839,17136825331159), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893)⟩,⟨powerIntervalFromScaled (144425651723605033/1000000000000000000:ℚ) (577260059013,579762545121), powerIntervalFromScaled (206309938671694499/1000000000000000000:ℚ) (976445893077,979897383572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16547432283532,16586977306959), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512)⟩,⟨powerIntervalFromScaled (194847701261705033/1000000000000000000:ℚ) (897548615935,900836331584), powerIntervalFromScaled (260900686102394499/1000000000000000000:ℚ) (1380140159797,1384291920151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (19854656970992,19919299347587), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20184526264994,20251824094148)⟩,⟨powerIntervalFromScaled (69821782643605501/1000000000000000000:ℚ) (197751295303,198931536423), powerIntervalFromScaled (141438039401894967/1000000000000000000:ℚ) (559745975795,562198807171)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17604311532602,17651560952802)⟩,⟨powerIntervalFromScaled (29830045932325861/200000000000000000:ℚ) (605308117669,607888449915), powerIntervalFromScaled (211965540351545557/1000000000000000000:ℚ) (1016154394837,1019684594827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17149937148539,17193836069297)⟩,⟨powerIntervalFromScaled (38984543602425861/200000000000000000:ℚ) (898057991953,901346797816), powerIntervalFromScaled (262022355007945557/1000000000000000000:ℚ) (1388894682549,1393059418263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20184526264994,20251824094148), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20517256194554,20587258596565)⟩,⟨powerIntervalFromScaled (71703490360554443/1000000000000000000:ℚ) (205656449112,206871571662), powerIntervalFromScaled (28883906942934139/200000000000000000:ℚ) (577224022741,579726407520)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17604311532602,17651560952802), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863)⟩,⟨powerIntervalFromScaled (154313960872623621/1000000000000000000:ℚ) (636448316822,639112764839), powerIntervalFromScaled (109028678847660723/500000000000000000:ℚ) (1059490738681,1063104150590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17149937148539,17193836069297), powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296)⟩,⟨powerIntervalFromScaled (195349955929323621/1000000000000000000:ℚ) (900960778289,904255788592), powerIntervalFromScaled (131747398050810723/500000000000000000:ℚ) (1400413932565,1404595613711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20517256194554,20587258596565), powerIntervalFromScaled (18202189433/12848736000:ℚ) (20852849199054,20925605561781)⟩,⟨powerIntervalFromScaled (36618554249939277/500000000000000000:ℚ) (212172502673,213416028370), powerIntervalFromScaled (147051763219176379/1000000000000000000:ℚ) (592797505146,595343364554)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18123206856895,18174350956836)⟩,⟨powerIntervalFromScaled (15991809034781747/100000000000000000:ℚ) (670807449698,673562023087), powerIntervalFromScaled (1796691979381441/8000000000000000:ℚ) (1106579255843,1110280033548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17763787758966,17812226486992)⟩,⟨powerIntervalFromScaled (19613053733221747/100000000000000000:ℚ) (906272061281,909578387198), powerIntervalFromScaled (2122552035395041/8000000000000000:ℚ) (1414727496572,1418930033338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (20852849199054,20925605561781), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21191307701174,21266867678413)⟩,⟨powerIntervalFromScaled (595372982227359/8000000000000000:ℚ) (217249802114,218515247693), powerIntervalFromScaled (14933358180988253/100000000000000000:ℚ) (606405209485,608988545880)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18123206856895,18174350956836), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398)⟩,⟨powerIntervalFromScaled (165963841670969597/1000000000000000000:ℚ) (708519195690,711369611559), powerIntervalFromScaled (11577702367129231/50000000000000000:ℚ) (1157549998250,1161341915979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17763787758966,17812226486992), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703)⟩,⟨powerIntervalFromScaled (197265564240469597/1000000000000000000:ℚ) (914012971396,917335704561), powerIntervalFromScaled (13374797856774231/50000000000000000:ℚ) (1431869980229,1436097205217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21191307701174,21266867678413), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21532634107135,21611047617019)⟩,⟨powerIntervalFromScaled (3762801854265769/50000000000000000:ℚ) (220849532798,222130409493), powerIntervalFromScaled (151263867991130403/1000000000000000000:ℚ) (617993791832,620608677760)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18650037739767,18705208661270)⟩,⟨powerIntervalFromScaled (43113104438190657/250000000000000000:ℚ) (749723592023,752675241576), powerIntervalFromScaled (59740269248653037/250000000000000000:ℚ) (1212538375782,1216424796619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18389004935769,18442171647910)⟩,⟨powerIntervalFromScaled (49689029772190657/250000000000000000:ℚ) (924210686538,927554882308), powerIntervalFromScaled (67506653533928037/250000000000000000:ℚ) (1451880966866,1456136617151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21532634107135,21611047617019), powerIntervalFromScaled (148963697653/102789888000:ℚ) (21876830806934,21958148030347)⟩,⟨powerIntervalFromScaled (18934843213171963/250000000000000000:ℚ) (222943364305,224233175510), powerIntervalFromScaled (38210379788734343/250000000000000000:ℚ) (627517540314,630158106640)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18650037739767,18705208661270), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345)⟩,⟨powerIntervalFromScaled (44846250381717251/250000000000000000:ℚ) (794566527026,797624441378), powerIntervalFromScaled (246808638257783617/1000000000000000000:ℚ) (1271684804401,1275668648481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18389004935769,18442171647910), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581)⟩,⟨powerIntervalFromScaled (50150816350817251/250000000000000000:ℚ) (936898405103,940269065512), powerIntervalFromScaled (272911918657583617/1000000000000000000:ℚ) (1474804959000,1479092657966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (21876830806934,21958148030347), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22223900174572,22308171553596)⟩,⟨powerIntervalFromScaled (75870668458916383/1000000000000000000:ℚ) (223513238884,224805476581), powerIntervalFromScaled (38516362974557749/250000000000000000:ℚ) (634938194515,637598617792)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277)⟩,⟨powerIntervalFromScaled (159512389265635139/1000000000000000000:ℚ) (668300629975,671048720084), powerIntervalFromScaled (145333904953579789/500000000000000000:ℚ) (1618388154894,1622864598792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458)⟩,⟨powerIntervalFromScaled (170297057147535139/1000000000000000000:ℚ) (735953438781,738871649624), powerIntervalFromScaled (155861420902179789/500000000000000000:ℚ) (1794107842959,1798789083379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22223900174572,22308171553596), powerIntervalFromScaled (76154939921/51394944000:ℚ) (22926666330756,23016998384346)⟩,⟨powerIntervalFromScaled (20039467341370211/500000000000000000:ℚ) (87255162363,87884920117), powerIntervalFromScaled (190522359341264861/1000000000000000000:ℚ) (868336602217,871561052460)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (154930542519612769/500000000000000000:ℚ) (1778336631192,1783000598163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (160280609365462769/500000000000000000:ℚ) (1869586521860,1874347547688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (22926666330756,23016998384346), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23640951256279,23737548849002)⟩,⟨powerIntervalFromScaled (18643316537687231/500000000000000000:ℚ) (78444798105,79023724372), powerIntervalFromScaled (191778577445707459/1000000000000000000:ℚ) (876788658726,880031565253)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T11Pack4Fast.wy smallRowParametersB1T11Pack4Fast.wz smallRowParametersB1T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8083480273129/8000000000000:ℚ),(7782512273129/8000000000000:ℚ),(-607673/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437), powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586)⟩,⟨powerIntervalFromScaled (800042487562990937/1000000000000000000:ℚ) (7197721962217,7201312553884), powerIntervalFromScaled (480864036589110959/500000000000000000:ℚ) (9441047985881,9441871644901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (232871063/642436800:ℚ) (1163280490947,1175145369300)⟩,⟨powerIntervalFromScaled (748949440191590937/1000000000000000000:ℚ) (6530573412751,6534795207318), powerIntervalFromScaled (457117066524710959/500000000000000000:ℚ) (8761959434638,8763716009774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407)⟩,⟨powerIntervalFromScaled (694592018580890937/1000000000000000000:ℚ) (5844134598160,5848897741885), powerIntervalFromScaled (440257673425310959/500000000000000000:ℚ) (8289835283884,8292193806558)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (655733143095,664214895586), powerIntervalFromScaled (1401204777/4282912000:ℚ) (936044317649,946561391916)⟩,⟨powerIntervalFromScaled (178134265722952283/200000000000000000:ℚ) (8431151445030,8433333961705), powerIntervalFromScaled (60396084999376839/62500000000000000:ℚ) (9507816562703,9508544412345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1163280490947,1175145369300), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1423760491177,1436911958838)⟩,⟨powerIntervalFromScaled (168327254384512283/200000000000000000:ℚ) (7756010680337,7759000600061), powerIntervalFromScaled (57223914075301839/62500000000000000:ℚ) (8781015002513,8782746458853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076)⟩,⟨powerIntervalFromScaled (155034119559752283/200000000000000000:ℚ) (6870351332438,6874263934822), powerIntervalFromScaled (53841699338276839/62500000000000000:ℚ) (8026869484066,8029545762204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (936044317649,946561391916), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345)⟩,⟨powerIntervalFromScaled (902605310681123191/1000000000000000000:ℚ) (8598185974207,8600155830792), powerIntervalFromScaled (38976257176165879/40000000000000000:ℚ) (9625065968694,9625623856196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1423760491177,1436911958838), powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148)⟩,⟨powerIntervalFromScaled (858141129700823191/1000000000000000000:ℚ) (7981232425690,7983962532291), powerIntervalFromScaled (37025392482053879/40000000000000000:ℚ) (8923481229106,8925022912874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2086089310783,2101568700076), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496)⟩,⟨powerIntervalFromScaled (778280767166023191/1000000000000000000:ℚ) (6911019635866,6914893499129), powerIntervalFromScaled (34376077203629879/40000000000000000:ℚ) (7998522093384,8001231853384)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599)⟩,⟨powerIntervalFromScaled (36003427199056441/40000000000000000:ℚ) (8562832161547,8564847442188), powerIntervalFromScaled (484158366501634951/500000000000000000:ℚ) (9536535494065,9537221914851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2028823896707,2044146732133)⟩,⟨powerIntervalFromScaled (34510523928920441/40000000000000000:ℚ) (8044673360900,8047328532831), powerIntervalFromScaled (462020940062784951/500000000000000000:ℚ) (8900856020553,8902428073852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984)⟩,⟨powerIntervalFromScaled (30728369017516441/40000000000000000:ℚ) (6779605268378,6783602993792), powerIntervalFromScaled (422195974756684951/500000000000000000:ℚ) (7793469744833,7796417131498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410)⟩,⟨powerIntervalFromScaled (441629556880565363/500000000000000000:ℚ) (8327937875311,8330249298840), powerIntervalFromScaled (94827980212503667/100000000000000000:ℚ) (9247108041609,9248205920138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2028823896707,2044146732133), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2373973574464,2390131242861)⟩,⟨powerIntervalFromScaled (427849510008015363/500000000000000000:ℚ) (7947777411166,7950546726632), powerIntervalFromScaled (91107860869143667/100000000000000000:ℚ) (8717420717301,8719235757721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946)⟩,⟨powerIntervalFromScaled (372570658953765363/500000000000000000:ℚ) (6481689768371,6485953873820), powerIntervalFromScaled (81669837093213667/100000000000000000:ℚ) (7419672988668,7423032364198)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (458894169442962769/500000000000000000:ℚ) (8812212660933,8813902857775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2373973574464,2390131242861), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (445146321276912769/500000000000000000:ℚ) (8425868417056,8428057578559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (389928076175462769/500000000000000000:ℚ) (6931648661302,6935502735362)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708)⟩,⟨powerIntervalFromScaled (1707480747823/2500000000000:ℚ) (5700853570769,5705714745510), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (698613189/1070728000:ℚ) (4044475002548,4061781707004)⟩,⟨powerIntervalFromScaled (1803779573249/2500000000000:ℚ) (6181021575110,6185533472456), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5925951817620,5940595907412)⟩,⟨powerIntervalFromScaled (1334076023147/2500000000000:ℚ) (3962512983117,3968080387440), powerIntervalFromScaled (170013856782295793/250000000000000000:ℚ) (5664758828669,5669643843591)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708), powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553)⟩,⟨powerIntervalFromScaled (54586813598256333/100000000000000000:ℚ) (4097177498866,4102726143252), powerIntervalFromScaled (29808365819487559/40000000000000000:ℚ) (6482559415798,6486822773399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4044475002548,4061781707004), powerIntervalFromScaled (232871063/321218400:ℚ) (5056709857638,5073000258179)⟩,⟨powerIntervalFromScaled (63411897581996333/100000000000000000:ℚ) (5109904821183,5115111033019), powerIntervalFromScaled (31350189132355559/40000000000000000:ℚ) (6982783829990,6986588450118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5925951817620,5940595907412), powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813)⟩,⟨powerIntervalFromScaled (39946271875656333/100000000000000000:ℚ) (2585844708432,2591154769924), powerIntervalFromScaled (23824281872067559/40000000000000000:ℚ) (4659139534414,4664539794903)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563)⟩,⟨powerIntervalFromScaled (16706268038986121/40000000000000000:ℚ) (2761296444350,2766691306589), powerIntervalFromScaled (135192538505207717/200000000000000000:ℚ) (5614581426140,5619499003056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5056709857638,5073000258179), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6189000646600,6203023837389)⟩,⟨powerIntervalFromScaled (22682670203682121/40000000000000000:ℚ) (4333842640289,4339342180256), powerIntervalFromScaled (152876309285967717/200000000000000000:ℚ) (6729874541649,6733918137088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299)⟩,⟨powerIntervalFromScaled (11205609040042121/40000000000000000:ℚ) (1532738677758,1537104977003), powerIntervalFromScaled (105829004744847717/200000000000000000:ℚ) (3913519234922,3919091754790)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563), powerIntervalFromScaled (159992501/171316480:ℚ) (8650416690434,8656334358241)⟩,⟨powerIntervalFromScaled (201514794248739041/500000000000000000:ℚ) (2619948910977,2625276833495), powerIntervalFromScaled (13900417700066719/25000000000000000:ℚ) (4209944716271,4215472477543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6189000646600,6203023837389), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6800603538349,6812983349711)⟩,⟨powerIntervalFromScaled (293682344675239041/500000000000000000:ℚ) (4564418754148,4569851587820), powerIntervalFromScaled (17646871779286719/25000000000000000:ℚ) (5984594077955,5989255951812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964222519264,9964390980139)⟩,⟨powerIntervalFromScaled (136111963153839041/500000000000000000:ℚ) (1469328321454,1473608413378), powerIntervalFromScaled (10449113592064219/25000000000000000:ℚ) (2764296824077,2769692986203)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8650416690434,8656334358241), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (355655464842270783/1000000000000000000:ℚ) (2178949937689,2183991491257), powerIntervalFromScaled (523874353835009063/1000000000000000000:ℚ) (3856198941993,3861776265156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6800603538349,6812983349711), powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709)⟩,⟨powerIntervalFromScaled (577841765873170783/1000000000000000000:ℚ) (4455763848599,4461230372924), powerIntervalFromScaled (708855669043509063/1000000000000000000:ℚ) (6021880566613,6026514713187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964222519264,9964390980139), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781)⟩,⟨powerIntervalFromScaled (232645945265970783/1000000000000000000:ℚ) (1165604375647,1169410379329), powerIntervalFromScaled (392493770952009063/1000000000000000000:ℚ) (2519628142869,2524901568013)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10753374938272,10757077313205)⟩,⟨powerIntervalFromScaled (311403871612657409/1000000000000000000:ℚ) (1791402622811,1796080915342), powerIntervalFromScaled (495270107997688269/1000000000000000000:ℚ) (3549911513792,3555492110445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709), powerIntervalFromScaled (232871063/256974720:ℚ) (8115537018702,8123534175331)⟩,⟨powerIntervalFromScaled (574758185400057409/1000000000000000000:ℚ) (4420761562564,4426238089154), powerIntervalFromScaled (718342513872988269/1000000000000000000:ℚ) (6141044818166,6145588015312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781), powerIntervalFromScaled (371798021/342632960:ℚ) (11881149051529,11890858842408)⟩,⟨powerIntervalFromScaled (198025718692357409/1000000000000000000:ℚ) (919209065182,922542755786), powerIntervalFromScaled (372554676003188269/1000000000000000000:ℚ) (2333256795581,2338412692145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10753374938272,10757077313205), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725)⟩,⟨powerIntervalFromScaled (270528912192368637/1000000000000000000:ℚ) (1455863461559,1460124718749), powerIntervalFromScaled (470660887079707793/1000000000000000000:ℚ) (3293013178414,3298565721977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8115537018702,8123534175331), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8819174633917,8824403491499)⟩,⟨powerIntervalFromScaled (578253678314968637/1000000000000000000:ℚ) (4460446258467,4465911413055), powerIntervalFromScaled (734444679036707793/1000000000000000000:ℚ) (6345014085721,6349393511497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11881149051529,11890858842408), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181)⟩,⟨powerIntervalFromScaled (168511385246768637/1000000000000000000:ℚ) (724607502441,727497867365), powerIntervalFromScaled (357883475754007793/1000000000000000000:ℚ) (2199099078535,2204156480079)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13090805698402,13107525759063)⟩,⟨powerIntervalFromScaled (58321088371477681/250000000000000000:ℚ) (1170321901235,1174136115888), powerIntervalFromScaled (11249736495548049/25000000000000000:ℚ) (3082075416337,3087582282072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8819174633917,8824403491499), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9553788544372,9555845863764)⟩,⟨powerIntervalFromScaled (147113085753952681/250000000000000000:ℚ) (4576882158197,4582310874831), powerIntervalFromScaled (18931504062210549/25000000000000000:ℚ) (6637664614715,6641791784982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511)⟩,⟨powerIntervalFromScaled (36054723085277681/250000000000000000:ℚ) (576042407701,578541468037), powerIntervalFromScaled (8713910980213049/25000000000000000:ℚ) (2115148847695,2120138341263)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13090805698402,13107525759063), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13713019494089,13733556333167)⟩,⟨powerIntervalFromScaled (263909067973732853/1000000000000000000:ℚ) (1403660388323,1407846819131), powerIntervalFromScaled (15215718733082259/40000000000000000:ℚ) (2405971772682,2411176116968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9553788544372,9555845863764), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932755738474,9933071864561)⟩,⟨powerIntervalFromScaled (643957514834332853/1000000000000000000:ℚ) (5227189182480,5232334796071), powerIntervalFromScaled (29363787349202259/40000000000000000:ℚ) (6340557886417,6344940997530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14527704914542,14553441889320)⟩,⟨powerIntervalFromScaled (181920512358432853/1000000000000000000:ℚ) (811175246946,814271530784), powerIntervalFromScaled (11674983190138259/40000000000000000:ℚ) (1628301378060,1632790118698)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13713019494089,13733556333167), powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658)⟩,⟨powerIntervalFromScaled (250117652292212367/1000000000000000000:ℚ) (1296894641845,1300918728497), powerIntervalFromScaled (370954708845062537/1000000000000000000:ℚ) (2318502482537,2323648132443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932755738474,9933071864561), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10317988504982,10319519384351)⟩,⟨powerIntervalFromScaled (655669416322912367/1000000000000000000:ℚ) (5367916415115,5372984060473), powerIntervalFromScaled (748981084406562537/1000000000000000000:ℚ) (6530980113923,6535201554140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14527704914542,14553441889320), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292)⟩,⟨powerIntervalFromScaled (175608680328812367/1000000000000000000:ℚ) (770035767656,773036042248), powerIntervalFromScaled (289486166799762537/1000000000000000000:ℚ) (1608700221569,1613164559096)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15003134648876,15032007811242)⟩,⟨powerIntervalFromScaled (237290419700156577/1000000000000000000:ℚ) (1200064177418,1203929498643), powerIntervalFromScaled (362493615827825831/1000000000000000000:ℚ) (2240979969473,2246069418089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10317988504982,10319519384351), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10710611044004,10714096358689)⟩,⟨powerIntervalFromScaled (669081564955456577/1000000000000000000:ℚ) (5530542320672,5535512908073), powerIntervalFromScaled (765739810093925831/1000000000000000000:ℚ) (6747508165268,6751535559527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101)⟩,⟨powerIntervalFromScaled (170665234514256577/1000000000000000000:ℚ) (738299830792,741223766977), powerIntervalFromScaled (288471834579825831/1000000000000000000:ℚ) (1600398952516,1604852846029)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15003134648876,15032007811242), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965)⟩,⟨powerIntervalFromScaled (28179539777081879/125000000000000000:ℚ) (1112756477069,1116468486942), powerIntervalFromScaled (71003465868762393/200000000000000000:ℚ) (2173189919509,2178226890762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10710611044004,10714096358689), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11110954499965,11116503275006)⟩,⟨powerIntervalFromScaled (85529597939069379/125000000000000000:ℚ) (5716170753124,5721021706220), powerIntervalFromScaled (156853937966202393/200000000000000000:ℚ) (6989547287138,6993345323603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813)⟩,⟨powerIntervalFromScaled (20887576528981879/125000000000000000:ℚ) (715683802888,718552077135), powerIntervalFromScaled (57768120085642393/200000000000000000:ℚ) (1603415325059,1607873021083)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16354403790203,16392575896076)⟩,⟨powerIntervalFromScaled (214563903394535721/1000000000000000000:ℚ) (1034567593423,1038133485721), powerIntervalFromScaled (348533163493894499/1000000000000000000:ℚ) (2114940666302,2119929985265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11110954499965,11116503275006), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11519033658488,11526756492251)⟩,⟨powerIntervalFromScaled (701145843777035721/1000000000000000000:ℚ) (5925592190018,5930297219080), powerIntervalFromScaled (804548464459094499/1000000000000000000:ℚ) (7257553143605,7261082414311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512)⟩,⟨powerIntervalFromScaled (164924824250935721/1000000000000000000:ℚ) (701990996064,704825043965), powerIntervalFromScaled (290601123107894499/1000000000000000000:ℚ) (1617840912232,1622316674628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16354403790203,16392575896076), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219)⟩,⟨powerIntervalFromScaled (40936273983985861/200000000000000000:ℚ) (965106291484,968534858612), powerIntervalFromScaled (171524065967610723/500000000000000000:ℚ) (2066065977345,2071013436766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11519033658488,11526756492251), powerIntervalFromScaled (232871063/214145600:ℚ) (11934863080010,11944872123005)⟩,⟨powerIntervalFromScaled (143963822528265861/200000000000000000:ℚ) (6159659797126,6164188468587), powerIntervalFromScaled (413292572553360723/500000000000000000:ℚ) (7552442104262,7555658340027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512), powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296)⟩,⟨powerIntervalFromScaled (32829497582445861/200000000000000000:ℚ) (697119675794,699941449880), powerIntervalFromScaled (146880864912310723/500000000000000000:ℚ) (1643842666739,1648350501124)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054)⟩,⟨powerIntervalFromScaled (19579657962601747/100000000000000000:ℚ) (903998495862,907299983787), powerIntervalFromScaled (16928448529519231/50000000000000000:ℚ) (2026427693046,2031339916486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11934863080010,11944872123005), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12358457106940,12370866041269)⟩,⟨powerIntervalFromScaled (74026658190451747/100000000000000000:ℚ) (6419286969419,6423604274762), powerIntervalFromScaled (42519421251554231/50000000000000000:ℚ) (7875182544470,7878036205281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703)⟩,⟨powerIntervalFromScaled (16477785656111747/100000000000000000:ℚ) (701069160241,703900889431), powerIntervalFromScaled (14916522016474231/50000000000000000:ℚ) (1681663395564,1686216767777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454)⟩,⟨powerIntervalFromScaled (46979271608590657/250000000000000000:ℚ) (850892028955,854077989665), powerIntervalFromScaled (335102157934083617/1000000000000000000:ℚ) (1995918179112,2000802480997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12358457106940,12370866041269), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12789829870481,12804753889889)⟩,⟨powerIntervalFromScaled (190624473722715657/250000000000000000:ℚ) (6705444653341,6709510578411), powerIntervalFromScaled (875966701540483617/1000000000000000000:ℚ) (8226792333412,8229228201159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581)⟩,⟨powerIntervalFromScaled (41706211455415657/250000000000000000:ℚ) (713943629486,716807576275), powerIntervalFromScaled (304314988509383617/1000000000000000000:ℚ) (1731621182937,1736232731177)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364)⟩,⟨powerIntervalFromScaled (181050158656935139/1000000000000000000:ℚ) (805461596381,808544739409), powerIntervalFromScaled (166326966594829789/500000000000000000:ℚ) (1974462551080,1979326793912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12789829870481,12804753889889), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13228995297122,13246551087634)⟩,⟨powerIntervalFromScaled (786522370329935139/1000000000000000000:ℚ) (7019158520820,7022927616585), powerIntervalFromScaled (451664047863179789/500000000000000000:ℚ) (8608336263803,8610293038146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458)⟩,⟨powerIntervalFromScaled (170297057147535139/1000000000000000000:ℚ) (735953438781,738871649624), powerIntervalFromScaled (155861420902179789/500000000000000000:ℚ) (1794107842959,1798789083379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (165615156353062769/500000000000000000:ℚ) (1962020630672,1966873079549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13228995297122,13246551087634), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (812349023860992541/1000000000000000000:ℚ) (7361506058102,7364927013826), powerIntervalFromScaled (466240235144012769/500000000000000000:ℚ) (9020923465616,9022333363718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (160280609365462769/500000000000000000:ℚ) (1869586521860,1874347547688)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (824323071453442591/1000000000000000000:ℚ) (7521998040755,7525247413318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223)⟩,⟨powerIntervalFromScaled (536232399599290937/1000000000000000000:ℚ) (3991024139459,3996588143270), powerIntervalFromScaled (368871257972660959/500000000000000000:ℚ) (6387052091695,6391396518522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (232871063/642436800:ℚ) (1163280490947,1175145369300)⟩,⟨powerIntervalFromScaled (748949440191590937/1000000000000000000:ℚ) (6530573412751,6534795207318), powerIntervalFromScaled (457117066524710959/500000000000000000:ℚ) (8761959434638,8763716009774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407)⟩,⟨powerIntervalFromScaled (694592018580890937/1000000000000000000:ℚ) (5844134598160,5848897741885), powerIntervalFromScaled (440257673425310959/500000000000000000:ℚ) (8289835283884,8292193806558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (112771992195272283/200000000000000000:ℚ) (4297767750532,4303276068775), powerIntervalFromScaled (29580351402753879/40000000000000000:ℚ) (6409603656073,6413929134505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1163280490947,1175145369300), powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148)⟩,⟨powerIntervalFromScaled (162535697098312283/200000000000000000:ℚ) (7365907029249,7369323350033), powerIntervalFromScaled (38067312482973879/40000000000000000:ℚ) (9296061064113,9297090302206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1704434848871,1718719585407), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496)⟩,⟨powerIntervalFromScaled (146563624591352283/200000000000000000:ℚ) (6324313034081,6328709539692), powerIntervalFromScaled (35902695051277879/40000000000000000:ℚ) (8527543804212,8529604204316)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469)⟩,⟨powerIntervalFromScaled (23827550467576441/40000000000000000:ℚ) (4660081725802,4665481647520), powerIntervalFromScaled (337757200075534951/500000000000000000:ℚ) (5609094038021,5614015134787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2028823896707,2044146732133)⟩,⟨powerIntervalFromScaled (34510523928920441/40000000000000000:ℚ) (8044673360900,8047328532831), powerIntervalFromScaled (462020940062784951/500000000000000000:ℚ) (8900856020553,8902428073852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2508676414738,2525093448496), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984)⟩,⟨powerIntervalFromScaled (30728369017516441/40000000000000000:ℚ) (6779605268378,6783602993792), powerIntervalFromScaled (422195974756684951/500000000000000000:ℚ) (7793469744833,7796417131498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469), powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067)⟩,⟨powerIntervalFromScaled (285121321297715363/500000000000000000:ℚ) (4369665266461,4375155638951), powerIntervalFromScaled (64414906277763667/100000000000000000:ℚ) (5229481089733,5234625479112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2028823896707,2044146732133), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2373973574464,2390131242861)⟩,⟨powerIntervalFromScaled (427849510008015363/500000000000000000:ℚ) (7947777411166,7950546726632), powerIntervalFromScaled (91107860869143667/100000000000000000:ℚ) (8717420717301,8719235757721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2972626274300,2989685459984), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946)⟩,⟨powerIntervalFromScaled (372570658953765363/500000000000000000:ℚ) (6481689768371,6485953873820), powerIntervalFromScaled (81669837093213667/100000000000000000:ℚ) (7419672988668,7423032364198)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (302411099210912769/500000000000000000:ℚ) (4765777384305,4771137482438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2373973574464,2390131242861), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (445146321276912769/500000000000000000:ℚ) (8425868417056,8428057578559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3478338476493,3495708263946), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (389928076175462769/500000000000000000:ℚ) (6931648661302,6935502735362)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445)⟩,⟨powerIntervalFromScaled (722778600711/2000000000000:ℚ) (2230924672476,2236006536046), powerIntervalFromScaled (125922172679895793/250000000000000000:ℚ) (3639207712704,3644791347290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (698613189/1070728000:ℚ) (4044475002548,4061781707004)⟩,⟨powerIntervalFromScaled (1803779573249/2500000000000:ℚ) (6181021575110,6185533472456), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5925951817620,5940595907412)⟩,⟨powerIntervalFromScaled (1334076023147/2500000000000:ℚ) (3962512983117,3968080387440), powerIntervalFromScaled (170013856782295793/250000000000000000:ℚ) (5664758828669,5669643843591)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445), powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488)⟩,⟨powerIntervalFromScaled (23605120458906333/100000000000000000:ℚ) (1190838237439,1194687826734), powerIntervalFromScaled (16914704909707559/40000000000000000:ℚ) (2812225472692,2817641733133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4044475002548,4061781707004), powerIntervalFromScaled (232871063/321218400:ℚ) (5056709857638,5073000258179)⟩,⟨powerIntervalFromScaled (63411897581996333/100000000000000000:ℚ) (5109904821183,5115111033019), powerIntervalFromScaled (31350189132355559/40000000000000000:ℚ) (6982783829990,6986588450118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5925951817620,5940595907412), powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813)⟩,⟨powerIntervalFromScaled (39946271875656333/100000000000000000:ℚ) (2585844708432,2591154769924), powerIntervalFromScaled (23824281872067559/40000000000000000:ℚ) (4659139534414,4664539794903)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886)⟩,⟨powerIntervalFromScaled (5216518113694121/40000000000000000:ℚ) (496639722749,498906526481), powerIntervalFromScaled (73022240910647717/200000000000000000:ℚ) (2264872300846,2269979498125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5056709857638,5073000258179), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6189000646600,6203023837389)⟩,⟨powerIntervalFromScaled (22682670203682121/40000000000000000:ℚ) (4333842640289,4339342180256), powerIntervalFromScaled (152876309285967717/200000000000000000:ℚ) (6729874541649,6733918137088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7409075084694,7419562828813), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299)⟩,⟨powerIntervalFromScaled (11205609040042121/40000000000000000:ℚ) (1532738677758,1537104977003), powerIntervalFromScaled (105829004744847717/200000000000000000:ℚ) (3913519234922,3919091754790)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780)⟩,⟨powerIntervalFromScaled (65505915321789041/500000000000000000:ℚ) (500004906879,502281925636), powerIntervalFromScaled (6702372118121719/25000000000000000:ℚ) (1436597886819,1440831865830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6189000646600,6203023837389), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6800603538349,6812983349711)⟩,⟨powerIntervalFromScaled (293682344675239041/500000000000000000:ℚ) (4564418754148,4569851587820), powerIntervalFromScaled (17646871779286719/25000000000000000:ℚ) (5984594077955,5989255951812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9068103921489,9072289128299), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964222519264,9964390980139)⟩,⟨powerIntervalFromScaled (136111963153839041/500000000000000000:ℚ) (1469328321454,1473608413378), powerIntervalFromScaled (10449113592064219/25000000000000000:ℚ) (2764296824077,2769692986203)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (101663584943870783/1000000000000000000:ℚ) (344054865988,345817703178), powerIntervalFromScaled (251956685128809063/1000000000000000000:ℚ) (1310973999084,1315020235757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6800603538349,6812983349711), powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709)⟩,⟨powerIntervalFromScaled (577841765873170783/1000000000000000000:ℚ) (4455763848599,4461230372924), powerIntervalFromScaled (708855669043509063/1000000000000000000:ℚ) (6021880566613,6026514713187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964222519264,9964390980139), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781)⟩,⟨powerIntervalFromScaled (232645945265970783/1000000000000000000:ℚ) (1165604375647,1169410379329), powerIntervalFromScaled (392493770952009063/1000000000000000000:ℚ) (2519628142869,2524901568013)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785)⟩,⟨powerIntervalFromScaled (78629898654657409/1000000000000000000:ℚ) (235596900060,236940077025), powerIntervalFromScaled (242278938042788269/1000000000000000000:ℚ) (1237434260353,1241362210700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709), powerIntervalFromScaled (232871063/256974720:ℚ) (8115537018702,8123534175331)⟩,⟨powerIntervalFromScaled (574758185400057409/1000000000000000000:ℚ) (4420761562564,4426238089154), powerIntervalFromScaled (718342513872988269/1000000000000000000:ℚ) (6141044818166,6145588015312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10900608597711,10905064474781), powerIntervalFromScaled (371798021/342632960:ℚ) (11881149051529,11890858842408)⟩,⟨powerIntervalFromScaled (198025718692357409/1000000000000000000:ℚ) (919209065182,922542755786), powerIntervalFromScaled (372554676003188269/1000000000000000000:ℚ) (2333256795581,2338412692145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820)⟩,⟨powerIntervalFromScaled (62051831282868637/1000000000000000000:ℚ) (166188277459,167224238534), powerIntervalFromScaled (239175097187207793/1000000000000000000:ℚ) (1214139382513,1218028497229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8115537018702,8123534175331), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8819174633917,8824403491499)⟩,⟨powerIntervalFromScaled (578253678314968637/1000000000000000000:ℚ) (4460446258467,4465911413055), powerIntervalFromScaled (734444679036707793/1000000000000000000:ℚ) (6345014085721,6349393511497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11881149051529,11890858842408), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181)⟩,⟨powerIntervalFromScaled (168511385246768637/1000000000000000000:ℚ) (724607502441,727497867365), powerIntervalFromScaled (357883475754007793/1000000000000000000:ℚ) (2199099078535,2204156480079)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644)⟩,⟨powerIntervalFromScaled (24780721256952681/250000000000000000:ℚ) (331456838150,333173976758), powerIntervalFromScaled (97463134484550371/500000000000000000:ℚ) (898082105835,901370963298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8819174633917,8824403491499), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9182600653103,9186294994645)⟩,⟨powerIntervalFromScaled (156351857481927681/250000000000000000:ℚ) (5006772295115,5012028424132), powerIntervalFromScaled (354719661224750371/500000000000000000:ℚ) (6029190139391,6033818809271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12906211866716,12921826422181), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13435499587622,13454317061290)⟩,⟨powerIntervalFromScaled (49651305815802681/250000000000000000:ℚ) (923176669993,926518697346), powerIntervalFromScaled (150367799584800371/500000000000000000:ℚ) (1701684633841,1706261587771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224)⟩,⟨powerIntervalFromScaled (19485122224118551/200000000000000000:ℚ) (323125556687,324812075320), powerIntervalFromScaled (4919247440900549/25000000000000000:ℚ) (910629909895,913945484799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9182600653103,9186294994645), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9553788544372,9555845863764)⟩,⟨powerIntervalFromScaled (126764655993318551/200000000000000000:ℚ) (5106393122592,5111601086384), powerIntervalFromScaled (18022939014245549/25000000000000000:ℚ) (6173519302668,6178037103862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13435499587622,13454317061290), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511)⟩,⟨powerIntervalFromScaled (37917965858378551/200000000000000000:ℚ) (862079424640,865290130942), powerIntervalFromScaled (7390691677948049/25000000000000000:ℚ) (1659255855113,1663782405481)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987)⟩,⟨powerIntervalFromScaled (97416426191732853/1000000000000000000:ℚ) (323080657116,324767009850), powerIntervalFromScaled (8012177263594259/40000000000000000:ℚ) (934841999411,938208388299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9553788544372,9555845863764), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932755738474,9933071864561)⟩,⟨powerIntervalFromScaled (643957514834332853/1000000000000000000:ℚ) (5227189182480,5232334796071), powerIntervalFromScaled (29363787349202259/40000000000000000:ℚ) (6340557886417,6344940997530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13975989584138,13998180370511), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14527704914542,14553441889320)⟩,⟨powerIntervalFromScaled (181920512358432853/1000000000000000000:ℚ) (811175246946,814271530784), powerIntervalFromScaled (11674983190138259/40000000000000000:ℚ) (1628301378060,1632790118698)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585)⟩,⟨powerIntervalFromScaled (99107823399512367/1000000000000000000:ℚ) (331382606815,333099474020), powerIntervalFromScaled (205540700970262537/1000000000000000000:ℚ) (971084441484,974525118720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932755738474,9933071864561), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10317988504982,10319519384351)⟩,⟨powerIntervalFromScaled (655669416322912367/1000000000000000000:ℚ) (5367916415115,5372984060473), powerIntervalFromScaled (748981084406562537/1000000000000000000:ℚ) (6530980113923,6535201554140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14527704914542,14553441889320), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292)⟩,⟨powerIntervalFromScaled (175608680328812367/1000000000000000000:ℚ) (770035767656,773036042248), powerIntervalFromScaled (289486166799762537/1000000000000000000:ℚ) (1608700221569,1613164559096)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142)⟩,⟨powerIntervalFromScaled (102511767910156577/1000000000000000000:ℚ) (348294089130,350072144643), powerIntervalFromScaled (212489092138425831/1000000000000000000:ℚ) (1019855965354,1023393380928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10317988504982,10319519384351), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10710611044004,10714096358689)⟩,⟨powerIntervalFromScaled (669081564955456577/1000000000000000000:ℚ) (5530542320672,5535512908073), powerIntervalFromScaled (765739810093925831/1000000000000000000:ℚ) (6747508165268,6751535559527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15090668260123,15120126744292), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101)⟩,⟨powerIntervalFromScaled (170665234514256577/1000000000000000000:ℚ) (738299830792,741223766977), powerIntervalFromScaled (288471834579825831/1000000000000000000:ℚ) (1600398952516,1604852846029)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142), powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270)⟩,⟨powerIntervalFromScaled (13454967535769379/125000000000000000:ℚ) (374275933704,376145579712), powerIntervalFromScaled (44231916578842393/200000000000000000:ℚ) (1081782054447,1085437212554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10710611044004,10714096358689), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11110954499965,11116503275006)⟩,⟨powerIntervalFromScaled (85529597939069379/125000000000000000:ℚ) (5716170753124,5721021706220), powerIntervalFromScaled (156853937966202393/200000000000000000:ℚ) (6989547287138,6993345323603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15664901938032,15698259663101), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813)⟩,⟨powerIntervalFromScaled (20887576528981879/125000000000000000:ℚ) (715683802888,718552077135), powerIntervalFromScaled (57768120085642393/200000000000000000:ℚ) (1603415325059,1607873021083)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893)⟩,⟨powerIntervalFromScaled (114502774712835721/1000000000000000000:ℚ) (409974880871,411965928285), powerIntervalFromScaled (231561773651294499/1000000000000000000:ℚ) (1157606928200,1161398945790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11110954499965,11116503275006), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11519033658488,11526756492251)⟩,⟨powerIntervalFromScaled (701145843777035721/1000000000000000000:ℚ) (5925592190018,5930297219080), powerIntervalFromScaled (804548464459094499/1000000000000000000:ℚ) (7257553143605,7261082414311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16250427913477,16287864987813), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512)⟩,⟨powerIntervalFromScaled (164924824250935721/1000000000000000000:ℚ) (701990996064,704825043965), powerIntervalFromScaled (290601123107894499/1000000000000000000:ℚ) (1617840912232,1622316674628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863)⟩,⟨powerIntervalFromScaled (24622298571105861/200000000000000000:ℚ) (456205474166,458346756635), powerIntervalFromScaled (121852457584110723/500000000000000000:ℚ) (1248184091384,1252129737689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11519033658488,11526756492251), powerIntervalFromScaled (232871063/214145600:ℚ) (11934863080010,11944872123005)⟩,⟨powerIntervalFromScaled (143963822528265861/200000000000000000:ℚ) (6159659797126,6164188468587), powerIntervalFromScaled (413292572553360723/500000000000000000:ℚ) (7552442104262,7555658340027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16847267811309,16888966687512), powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296)⟩,⟨powerIntervalFromScaled (32829497582445861/200000000000000000:ℚ) (697119675794,699941449880), powerIntervalFromScaled (146880864912310723/500000000000000000:ℚ) (1643842666739,1648350501124)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398)⟩,⟨powerIntervalFromScaled (13347613399161747/100000000000000000:ℚ) (513928810773,516247731895), powerIntervalFromScaled (12879896666389231/50000000000000000:ℚ) (1354466113835,1358579333427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11934863080010,11944872123005), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12358457106940,12370866041269)⟩,⟨powerIntervalFromScaled (74026658190451747/100000000000000000:ℚ) (6419286969419,6423604274762), powerIntervalFromScaled (42519421251554231/50000000000000000:ℚ) (7875182544470,7878036205281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17455442927026,17501588370296), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703)⟩,⟨powerIntervalFromScaled (16477785656111747/100000000000000000:ℚ) (701069160241,703900889431), powerIntervalFromScaled (14916522016474231/50000000000000000:ℚ) (1681663395564,1686216767777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345)⟩,⟨powerIntervalFromScaled (36401645486315657/250000000000000000:ℚ) (584230637552,586752659925), powerIntervalFromScaled (273249451368283617/1000000000000000000:ℚ) (1477494221046,1481785644080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12358457106940,12370866041269), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12789829870481,12804753889889)⟩,⟨powerIntervalFromScaled (190624473722715657/250000000000000000:ℚ) (6705444653341,6709510578411), powerIntervalFromScaled (875966701540483617/1000000000000000000:ℚ) (8226792333412,8229228201159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18074974237251,18125753294703), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581)⟩,⟨powerIntervalFromScaled (41706211455415657/250000000000000000:ℚ) (713943629486,716807576275), powerIntervalFromScaled (304314988509383617/1000000000000000000:ℚ) (1731621182937,1736232731177)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277)⟩,⟨powerIntervalFromScaled (159512389265635139/1000000000000000000:ℚ) (668300629975,671048720084), powerIntervalFromScaled (145333904953579789/500000000000000000:ℚ) (1618388154894,1622864598792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12789829870481,12804753889889), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13228995297122,13246551087634)⟩,⟨powerIntervalFromScaled (786522370329935139/1000000000000000000:ℚ) (7019158520820,7022927616585), powerIntervalFromScaled (451664047863179789/500000000000000000:ℚ) (8608336263803,8610293038146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18705882409701,18761484380581), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458)⟩,⟨powerIntervalFromScaled (170297057147535139/1000000000000000000:ℚ) (735953438781,738871649624), powerIntervalFromScaled (155861420902179789/500000000000000000:ℚ) (1794107842959,1798789083379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (154930542519612769/500000000000000000:ℚ) (1778336631192,1783000598163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13228995297122,13246551087634), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (812349023860992541/1000000000000000000:ℚ) (7361506058102,7364927013826), powerIntervalFromScaled (466240235144012769/500000000000000000:ℚ) (9020923465616,9022333363718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19348187812693,19408804219458), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (160280609365462769/500000000000000000:ℚ) (1869586521860,1874347547688)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T12Pack4Fast.wy smallRowParametersB1T12Pack4Fast.wz smallRowParametersB1T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7903930273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3343114273129/8000000000000:ℚ)):ℝ)*|v|^p+(((1209/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6770193273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6499321273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-16537/62500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7919735273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6828423273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-459793/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8083480273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7782512273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-607673/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB1T9Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB1T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB1T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB1T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
