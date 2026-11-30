-- Prove2me | solution 1 for Hlawka310.small_row_band_2_packet_12_13_14_15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:10:37.700341+00:00
-- url     : https://prove2.me/submissions/ed401e37-3fa0-44d4-8273-c23611d56997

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

def smallRowParametersB2T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8093401273129/8000000000000:ℚ),(7792657273129/8000000000000:ℚ),(-60917/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005), powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098)⟩,⟨powerIntervalFromScaled (200673770689176071/250000000000000000:ℚ) (7236478928392,7240001877833), powerIntervalFromScaled (192707025106859081/200000000000000000:ℚ) (9467992513812,9468771404092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (232871063/642436800:ℚ) (1151535406574,1163280490950)⟩,⟨powerIntervalFromScaled (187985086992876071/250000000000000000:ℚ) (6573237545983,6577388955442), powerIntervalFromScaled (183300366511139081/200000000000000000:ℚ) (8795726253690,8797424774554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874)⟩,⟨powerIntervalFromScaled (174456228044776071/250000000000000000:ℚ) (5889005692492,5893699713880), powerIntervalFromScaled (176601742627059081/200000000000000000:ℚ) (8326773977441,8329068604328)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098), powerIntervalFromScaled (1401204777/4282912000:ℚ) (925644096715,936044317652)⟩,⟨powerIntervalFromScaled (893112543912883611/1000000000000000000:ℚ) (8467373774130,8469493745826), powerIntervalFromScaled (1512941106797889/1562500000000000:ℚ) (9536722927988,9537403667529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1151535406574,1163280490950), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1410729393525,1423760491180)⟩,⟨powerIntervalFromScaled (844340926560083611/1000000000000000000:ℚ) (7795723818853,7798645413408), powerIntervalFromScaled (5736654610030931/6250000000000000:ℚ) (8814982647173,8816655873187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786)⟩,⟨powerIntervalFromScaled (778108044599483611/1000000000000000000:ℚ) (6912635133370,6916476908890), powerIntervalFromScaled (5399946216270931/6250000000000000:ℚ) (8064195144222,8066806348643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (925644096715,936044317652), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842)⟩,⟨powerIntervalFromScaled (904967816314991117/1000000000000000000:ℚ) (8633304638607,8635213978927), powerIntervalFromScaled (976268071837434071/1000000000000000000:ℚ) (9652700780512,9653214212562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1410729393525,1423760491180), powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619)⟩,⟨powerIntervalFromScaled (860692963437291117/1000000000000000000:ℚ) (8018927666682,8021592160598), powerIntervalFromScaled (927759542156434071/1000000000000000000:ℚ) (8955189565496,8956676721118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2070723937034,2086089310786), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741)⟩,⟨powerIntervalFromScaled (781043032825091117/1000000000000000000:ℚ) (6951042519454,6954847654383), powerIntervalFromScaled (861760087805534071/1000000000000000000:ℚ) (8033563881071,8036211186945)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374)⟩,⟨powerIntervalFromScaled (225582416232827167/250000000000000000:ℚ) (8596290851363,8598247595307), powerIntervalFromScaled (970085002376791743/1000000000000000000:ℚ) (9562864308054,9563507520622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2013615920596,2028823896710)⟩,⟨powerIntervalFromScaled (216282117874427167/250000000000000000:ℚ) (8079819241352,8082411964105), powerIntervalFromScaled (925999645076291743/1000000000000000000:ℚ) (8930200446209,8931721008283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303)⟩,⟨powerIntervalFromScaled (192687058434602167/250000000000000000:ℚ) (6816624886703,6820556848611), powerIntervalFromScaled (846561338096791743/1000000000000000000:ℚ) (7825913600014,7828800975759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146)⟩,⟨powerIntervalFromScaled (177071585974446319/200000000000000000:ℚ) (8359397127971,8361651545592), powerIntervalFromScaled (949961322772974469/1000000000000000000:ℚ) (9272350711795,9273404866247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2013615920596,2028823896710), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2357925134485,2373973574467)⟩,⟨powerIntervalFromScaled (171572446708026319/200000000000000000:ℚ) (7980144076653,7982853921731), powerIntervalFromScaled (912881945070574469/1000000000000000000:ℚ) (8744646694150,8746412004911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496)⟩,⟨powerIntervalFromScaled (149485148667446319/200000000000000000:ℚ) (6515238835910,6519440558704), powerIntervalFromScaled (818677094273774469/1000000000000000000:ℚ) (7449515625393,7452816895627)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (459664163182862769/500000000000000000:ℚ) (8835676617683,8837322590005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2357925134485,2373973574467), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (445948743275862769/500000000000000000:ℚ) (8450425766551,8452566978460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (390792250120412769/500000000000000000:ℚ) (6958135635046,6961933968201)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768)⟩,⟨powerIntervalFromScaled (427935573077/625000000000:ℚ) (5726684601709,5731490292788), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (698613189/1070728000:ℚ) (4027242039631,4044475002551)⟩,⟨powerIntervalFromScaled (7232424997449/10000000000000:ℚ) (6207381504991,6211837125085), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5911343826796,5925951817623)⟩,⟨powerIntervalFromScaled (5350948182377/10000000000000:ℚ) (3984116602348,3989637549642), powerIntervalFromScaled (681447052508401637/1000000000000000000:ℚ) (5686726760061,5691558886617)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768), powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679)⟩,⟨powerIntervalFromScaled (547046623201925531/1000000000000000000:ℚ) (4115768299193,4121270066188), powerIntervalFromScaled (186518534849522833/250000000000000000:ℚ) (6497906976922,6502123584612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4027242039631,4044475002551), powerIntervalFromScaled (232871063/321218400:ℚ) (5040471768777,5056709857641)⟩,⟨powerIntervalFromScaled (635465477105725531/1000000000000000000:ℚ) (5131103931601,5136258502658), powerIntervalFromScaled (196161233717047833/250000000000000000:ℚ) (6998270278233,7002029920792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5911343826796,5925951817623), powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697)⟩,⟨powerIntervalFromScaled (400228954400125531/1000000000000000000:ℚ) (2598472806018,2603747595507), powerIntervalFromScaled (149058689037922833/250000000000000000:ℚ) (4671776389124,4677129512966)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291)⟩,⟨powerIntervalFromScaled (417789290661965929/1000000000000000000:ℚ) (2767984019969,2773339170799), powerIntervalFromScaled (676030626402216389/1000000000000000000:ℚ) (5620330173884,5625205292247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5040471768777,5056709857641), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6175009158075,6189000646603)⟩,⟨powerIntervalFromScaled (567647453830765929/1000000000000000000:ℚ) (4345883482030,4351336623810), powerIntervalFromScaled (764615847444216389/1000000000000000000:ℚ) (6736956096267,6740961352177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492)⟩,⟨powerIntervalFromScaled (279737126341865929/1000000000000000000:ℚ) (1533851020296,1538184307591), powerIntervalFromScaled (528802807794316389/1000000000000000000:ℚ) (3915362144845,3920890520582)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291), powerIntervalFromScaled (159992501/171316480:ℚ) (8644503068083,8650416690437)⟩,⟨powerIntervalFromScaled (80449081897320919/200000000000000000:ℚ) (2617762807158,2623047561349), powerIntervalFromScaled (55534719201180909/100000000000000000:ℚ) (4208004298462,4213488840692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6175009158075,6189000646603), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6788246222235,6800603538352)⟩,⟨powerIntervalFromScaled (117445344939020919/200000000000000000:ℚ) (4568271952721,4573660666374), powerIntervalFromScaled (70565147693690909/100000000000000000:ℚ) (5986466599148,5991090327164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964054061241,9964222519267)⟩,⟨powerIntervalFromScaled (54172965320720919/200000000000000000:ℚ) (1462793732269,1467030982074), powerIntervalFromScaled (41676032820530909/100000000000000000:ℚ) (2757956995209,2763307837033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8644503068083,8650416690437), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (354197779806381447/1000000000000000000:ℚ) (2170830652517,2175825993307), powerIntervalFromScaled (130665324031298929/250000000000000000:ℚ) (3848623325498,3854157174638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6788246222235,6800603538352), powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016)⟩,⟨powerIntervalFromScaled (577270185681681447/1000000000000000000:ℚ) (4454737449564,4460161141466), powerIntervalFromScaled (177071745177498929/250000000000000000:ℚ) (6019400624697,6024000057865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964054061241,9964222519267), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291)⟩,⟨powerIntervalFromScaled (230590990254181447/1000000000000000000:ℚ) (1154240385425,1157996588821), powerIntervalFromScaled (97676549202348929/250000000000000000:ℚ) (2507996093841,2513221241574)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10757077313202,10760780962858)⟩,⟨powerIntervalFromScaled (77310387685332217/250000000000000000:ℚ) (1777756586790,1782383096675), powerIntervalFromScaled (15421877377812717/31250000000000000:ℚ) (3536807201699,3542343036690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016), powerIntervalFromScaled (232871063/256974720:ℚ) (8107547734820,8115537018705)⟩,⟨powerIntervalFromScaled (143441486289157217/250000000000000000:ℚ) (4414997003447,4420431915905), powerIntervalFromScaled (11210268218789171/15625000000000000:ℚ) (6134444088119,6138956539071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291), powerIntervalFromScaled (371798021/342632960:ℚ) (11890858842405,11900576568546)⟩,⟨powerIntervalFromScaled (48815497543132217/250000000000000000:ℚ) (903656599044,906931285371), powerIntervalFromScaled (11568361874606467/31250000000000000:ℚ) (2316579676088,2321683373100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10757077313202,10760780962858), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758)⟩,⟨powerIntervalFromScaled (267640676005402381/1000000000000000000:ℚ) (1437240783541,1441442238574), powerIntervalFromScaled (468329198072349031/1000000000000000000:ℚ) (3274544327537,3280049916988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8107547734820,8115537018705), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8813948874672,8819174633920)⟩,⟨powerIntervalFromScaled (576866079689202381/1000000000000000000:ℚ) (4450148795779,4455573810594), powerIntervalFromScaled (733282155910549031/1000000000000000000:ℚ) (6334608172558,6338961585674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11890858842405,11900576568546), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882)⟩,⟨powerIntervalFromScaled (165037556193002381/1000000000000000000:ℚ) (705534182386,708354664302), powerIntervalFromScaled (354951045152049031/1000000000000000000:ℚ) (2177628392163,2182629106883)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199)⟩,⟨powerIntervalFromScaled (229657957620657401/1000000000000000000:ℚ) (1147373582974,1151117775610), powerIntervalFromScaled (11177489650464279/25000000000000000:ℚ) (3058444615937,3063901618058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8813948874672,8819174633920), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9551731667913,9553788544375)⟩,⟨powerIntervalFromScaled (586705820703057401/1000000000000000000:ℚ) (4562309407670,4567700064828), powerIntervalFromScaled (18896745345589279/25000000000000000:ℚ) (6623852941450,6627959813582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950)⟩,⟨powerIntervalFromScaled (140044036045557401/1000000000000000000:ℚ) (554063128556,556480416666), powerIntervalFromScaled (8627051476824279/25000000000000000:ℚ) (2089109671440,2094037869399)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13733556333164,13754123928542)⟩,⟨powerIntervalFromScaled (129973269019328051/500000000000000000:ℚ) (1376847824008,1380961936450), powerIntervalFromScaled (188434389426175337/500000000000000000:ℚ) (2378372412823,2383517828630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9551731667913,9553788544375), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932439622450,9932755738477)⟩,⟨powerIntervalFromScaled (321041678522578051/500000000000000000:ℚ) (5209939086055,5215053199841), powerIntervalFromScaled (366224093983525337/500000000000000000:ℚ) (6324008310849,6328370387104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14553441889317,14579224459175)⟩,⟨powerIntervalFromScaled (88718242487678051/500000000000000000:ℚ) (784906436307,787917812465), powerIntervalFromScaled (143901658853775337/500000000000000000:ℚ) (1599382366799,1603799819938)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13733556333164,13754123928542), powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767)⟩,⟨powerIntervalFromScaled (245808705365430871/1000000000000000000:ℚ) (1268069732595,1272016328981), powerIntervalFromScaled (91783891877073721/250000000000000000:ℚ) (2288526378785,2293610320615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932439622450,9932755738477), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10319519384348,10321050490853)⟩,⟨powerIntervalFromScaled (653670228856830871/1000000000000000000:ℚ) (5348891093351,5353929547147), powerIntervalFromScaled (186811809644923721/250000000000000000:ℚ) (6512948989501,6517152682833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14553441889317,14579224459175), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347)⟩,⟨powerIntervalFromScaled (170811004507430871/1000000000000000000:ℚ) (742155686917,745065832749), powerIntervalFromScaled (71286752973248721/250000000000000000:ℚ) (1577705057707,1582095125469)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15032007811239,15060936539294)⟩,⟨powerIntervalFromScaled (116318580535855069/500000000000000000:ℚ) (1169345398048,1173127805501), powerIntervalFromScaled (358383408547993339/1000000000000000000:ℚ) (2208689359430,2213714224182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10319519384348,10321050490853), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10714096358686,10717582807519)⟩,⟨powerIntervalFromScaled (333486267124605069/500000000000000000:ℚ) (5509852871316,5514796902620), powerIntervalFromScaled (763935172578693339/1000000000000000000:ℚ) (6728131645948,6732144933383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987)⟩,⟨powerIntervalFromScaled (82780986401205069/500000000000000000:ℚ) (708836019266,711664700831), powerIntervalFromScaled (283874436584593339/1000000000000000000:ℚ) (1567353600423,1571730433049)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15032007811239,15060936539294), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872)⟩,⟨powerIntervalFromScaled (220441680035886437/1000000000000000000:ℚ) (1080255771610,1083879247286), powerIntervalFromScaled (87655177969643507/250000000000000000:ℚ) (2138643058188,2143612516222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10714096358686,10717582807519), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11116503275003,11122054821084)⟩,⟨powerIntervalFromScaled (682034151314686437/1000000000000000000:ℚ) (5693938638514,5698766024944), powerIntervalFromScaled (195602964283468507/250000000000000000:ℚ) (6968978323204,6972766238017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154)⟩,⟨powerIntervalFromScaled (161700802607686437/1000000000000000000:ℚ) (684641470205,687409523042), powerIntervalFromScaled (70998881673168507/250000000000000000:ℚ) (1568337638235,1572715733450)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16392575896073,16430837097807)⟩,⟨powerIntervalFromScaled (209231612644540637/1000000000000000000:ℚ) (1000388021104,1003859617789), powerIntervalFromScaled (85963883036491903/250000000000000000:ℚ) (2078190988932,2083109855434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11116503275003,11122054821084), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11526756492248,11534484503717)⟩,⟨powerIntervalFromScaled (698866872053540637/1000000000000000000:ℚ) (5901951170937,5906635994254), powerIntervalFromScaled (200663999360466903/250000000000000000:ℚ) (7235960362367,7239483840020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104)⟩,⟨powerIntervalFromScaled (159238445114840637/1000000000000000000:ℚ) (669353350447,672082430801), powerIntervalFromScaled (71379956540291903/250000000000000000:ℚ) (1580741759310,1585135690285)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16392575896073,16430837097807), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379)⟩,⟨powerIntervalFromScaled (39803183762539753/200000000000000000:ℚ) (929339767803,932668193102), powerIntervalFromScaled (338095596424455777/1000000000000000000:ℚ) (2027161464019,2032035566127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11526756492248,11534484503717), powerIntervalFromScaled (232871063/214145600:ℚ) (11944872123002,11954889559972)⟩,⟨powerIntervalFromScaled (143496410010679753/200000000000000000:ℚ) (6134757216621,6139269426368), powerIntervalFromScaled (824677536806955777/1000000000000000000:ℚ) (7530010186421,7533225298381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104), powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276)⟩,⟨powerIntervalFromScaled (31637085124599753/200000000000000000:ℚ) (662849298585,665561639769), powerIntervalFromScaled (288456517280855777/1000000000000000000:ℚ) (1604727437436,1609151574845)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582)⟩,⟨powerIntervalFromScaled (94901599076407219/500000000000000000:ℚ) (866723677237,869919147856), powerIntervalFromScaled (66669665771700187/200000000000000000:ℚ) (1985410444441,1990246484568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11944872123002,11954889559972), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12370866041266,12383287435212)⟩,⟨powerIntervalFromScaled (368945316294907219/500000000000000000:ℚ) (6393285092971,6397590068962), powerIntervalFromScaled (169697214315980187/200000000000000000:ℚ) (7852113442264,7854970979723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657)⟩,⟨powerIntervalFromScaled (79275937622657219/500000000000000000:ℚ) (665110391799,667828563121), powerIntervalFromScaled (58562889370160187/200000000000000000:ℚ) (1640533823466,1645002051124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307)⟩,⟨powerIntervalFromScaled (181601716847817743/1000000000000000000:ℚ) (812172402768,815246495528), powerIntervalFromScaled (164810436344286723/500000000000000000:ℚ) (1952824209902,1957629625593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12370866041266,12383287435212), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12804753889886,12819695323628)⟩,⟨powerIntervalFromScaled (760103189315717743/1000000000000000000:ℚ) (6678522041781,6682580156590), powerIntervalFromScaled (437045437483536723/500000000000000000:ℚ) (8203306503303,8205751562915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557)⟩,⟨powerIntervalFromScaled (160347559222817743/1000000000000000000:ℚ) (676225845593,678972509781), powerIntervalFromScaled (149301074811836723/500000000000000000:ℚ) (1688477412548,1693002836250)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101)⟩,⟨powerIntervalFromScaled (174419431686756061/1000000000000000000:ℚ) (765343850203,768309351492), powerIntervalFromScaled (10216253437804089/31250000000000000:ℚ) (1929321803835,1934104624451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12804753889886,12819695323628), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13246551087631,13264130175888)⟩,⟨powerIntervalFromScaled (784129938008056061/1000000000000000000:ℚ) (6991511415770,6995277598290), powerIntervalFromScaled (14085951851034857/15625000000000000:ℚ) (8584673899567,8586645472028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830)⟩,⟨powerIntervalFromScaled (163581902313856061/1000000000000000000:ℚ) (696395020920,699192685121), powerIntervalFromScaled (4778560459328607/15625000000000000:ℚ) (1748950664274,1753545313575)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19682533127527,19745501365983)⟩,⟨powerIntervalFromScaled (103545750903174017/500000000000000000:ℚ) (985365412996,988807390343), powerIntervalFromScaled (144112298611214033/500000000000000000:ℚ) (1602829003033,1607250769434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13246551087631,13264130175888), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13470420451183,13489362945757)⟩,⟨powerIntervalFromScaled (416352671914474017/500000000000000000:ℚ) (7638133985467,7641231332789), powerIntervalFromScaled (446848404447714033/500000000000000000:ℚ) (8475527162463,8477636897696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19736816893787,19800216026777)⟩,⟨powerIntervalFromScaled (100810017863474017/500000000000000000:ℚ) (947291280728,950656630133), powerIntervalFromScaled (138735747856514033/500000000000000000:ℚ) (1515603269143,1519912376427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19682533127527,19745501365983), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (51200635772942719/250000000000000000:ℚ) (969378820387,972788898347), powerIntervalFromScaled (143563343623762769/500000000000000000:ℚ) (1593851594121,1598262102427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13470420451183,13489362945757), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (211629824801742719/250000000000000000:ℚ) (7825341671824,7828229697454), powerIntervalFromScaled (454168977440962769/500000000000000000:ℚ) (8680662431205,8682510772684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19736816893787,19800216026777), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (51200635772942719/250000000000000000:ℚ) (969378820387,972788898347), powerIntervalFromScaled (140849155310762769/500000000000000000:ℚ) (1549703121418,1554057148616)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206689504095617783/250000000000000000:ℚ) (7557984007962,7561168874262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005)⟩,⟨powerIntervalFromScaled (134941580241501071/250000000000000000:ℚ) (4035410838633,4040925079465), powerIntervalFromScaled (148149204237259081/200000000000000000:ℚ) (6429727909904,6434002394692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (232871063/642436800:ℚ) (1151535406574,1163280490950)⟩,⟨powerIntervalFromScaled (187985086992876071/250000000000000000:ℚ) (6573237545983,6577388955442), powerIntervalFromScaled (183300366511139081/200000000000000000:ℚ) (8795726253690,8797424774554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874)⟩,⟨powerIntervalFromScaled (174456228044776071/250000000000000000:ℚ) (5889005692492,5893699713880), powerIntervalFromScaled (176601742627059081/200000000000000000:ℚ) (8326773977441,8329068604328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (566971784841683611/1000000000000000000:ℚ) (4338272684974,4343727733578), powerIntervalFromScaled (742050849019734071/1000000000000000000:ℚ) (6446403282508,6450663711572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1151535406574,1163280490950), powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619)⟩,⟨powerIntervalFromScaled (815499264816183611/1000000000000000000:ℚ) (7406998228209,7410344480650), powerIntervalFromScaled (953678940851534071/1000000000000000000:ℚ) (9325803186422,9326782744682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1690268836590,1704434848874), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741)⟩,⟨powerIntervalFromScaled (735849334203983611/1000000000000000000:ℚ) (6367273094954,6371599643905), powerIntervalFromScaled (899805597849934071/1000000000000000000:ℚ) (8560925438189,8562927250945)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848)⟩,⟨powerIntervalFromScaled (149549731395977167/250000000000000000:ℚ) (4694443675981,4699788542602), powerIntervalFromScaled (677768036777891743/1000000000000000000:ℚ) (5641600769196,5646462242590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2013615920596,2028823896710)⟩,⟨powerIntervalFromScaled (216282117874427167/250000000000000000:ℚ) (8079819241352,8082411964105), powerIntervalFromScaled (925999645076291743/1000000000000000000:ℚ) (8930200446209,8931721008283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2492366117230,2508676414741), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303)⟩,⟨powerIntervalFromScaled (192687058434602167/250000000000000000:ℚ) (6816624886703,6820556848611), powerIntervalFromScaled (846561338096791743/1000000000000000000:ℚ) (7825913600014,7828800975759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848), powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787)⟩,⟨powerIntervalFromScaled (114478357881626319/200000000000000000:ℚ) (4399444337215,4404883494666), powerIntervalFromScaled (646102710398474469/1000000000000000000:ℚ) (5258007098122,5263095661760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2013615920596,2028823896710), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2357925134485,2373973574467)⟩,⟨powerIntervalFromScaled (171572446708026319/200000000000000000:ℚ) (7980144076653,7982853921731), powerIntervalFromScaled (912881945070574469/1000000000000000000:ℚ) (8744646694150,8746412004911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2955664428564,2972626274303), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496)⟩,⟨powerIntervalFromScaled (149485148667446319/200000000000000000:ℚ) (6515238835910,6519440558704), powerIntervalFromScaled (818677094273774469/1000000000000000000:ℚ) (7449515625393,7452816895627)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (303209503524212769/500000000000000000:ℚ) (4789687145489,4794995526877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2357925134485,2373973574467), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (445948743275862769/500000000000000000:ℚ) (8450425766551,8452566978460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3461054997594,3478338476496), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (390792250120412769/500000000000000000:ℚ) (6958135635046,6961933968201)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213)⟩,⟨powerIntervalFromScaled (3623553941787/10000000000000:ℚ) (2244809104683,2249861226064), powerIntervalFromScaled (504751224781001637/1000000000000000000:ℚ) (3656112431061,3661652202728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (698613189/1070728000:ℚ) (4027242039631,4044475002551)⟩,⟨powerIntervalFromScaled (7232424997449/10000000000000:ℚ) (6207381504991,6211837125085), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5911343826796,5925951817623)⟩,⟨powerIntervalFromScaled (5350948182377/10000000000000:ℚ) (3984116602348,3989637549642), powerIntervalFromScaled (681447052508401637/1000000000000000000:ℚ) (5686726760061,5691558886617)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213), powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407)⟩,⟨powerIntervalFromScaled (236195135229125531/1000000000000000000:ℚ) (1195760043638,1199587570376), powerIntervalFromScaled (105749852213922833/250000000000000000:ℚ) (2818934147081,2824310352476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4027242039631,4044475002551), powerIntervalFromScaled (232871063/321218400:ℚ) (5040471768777,5056709857641)⟩,⟨powerIntervalFromScaled (635465477105725531/1000000000000000000:ℚ) (5131103931601,5136258502658), powerIntervalFromScaled (196161233717047833/250000000000000000:ℚ) (6998270278233,7002029920792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5911343826796,5925951817623), powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697)⟩,⟨powerIntervalFromScaled (400228954400125531/1000000000000000000:ℚ) (2598472806018,2603747595507), powerIntervalFromScaled (149058689037922833/250000000000000000:ℚ) (4671776389124,4677129512966)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308)⟩,⟨powerIntervalFromScaled (129315125460265929/1000000000000000000:ℚ) (492737922928,494975019166), powerIntervalFromScaled (364147965203016389/1000000000000000000:ℚ) (2261171457944,2266235637774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5040471768777,5056709857641), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6175009158075,6189000646603)⟩,⟨powerIntervalFromScaled (567647453830765929/1000000000000000000:ℚ) (4345883482030,4351336623810), powerIntervalFromScaled (764615847444216389/1000000000000000000:ℚ) (6736956096267,6740961352177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7398602165276,7409075084697), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492)⟩,⟨powerIntervalFromScaled (279737126341865929/1000000000000000000:ℚ) (1533851020296,1538184307591), powerIntervalFromScaled (528802807794316389/1000000000000000000:ℚ) (3915362144845,3920890520582)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104)⟩,⟨powerIntervalFromScaled (25788721583980919/200000000000000000:ℚ) (490655973393,492886757700), powerIntervalFromScaled (26619620675610909/100000000000000000:ℚ) (1425839578389,1430024842373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6175009158075,6189000646603), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6788246222235,6800603538352)⟩,⟨powerIntervalFromScaled (117445344939020919/200000000000000000:ℚ) (4568271952721,4573660666374), powerIntervalFromScaled (70565147693690909/100000000000000000:ℚ) (5986466599148,5991090327164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9063920645391,9068103921492), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964054061241,9964222519267)⟩,⟨powerIntervalFromScaled (54172965320720919/200000000000000000:ℚ) (1462793732269,1467030982074), powerIntervalFromScaled (41676032820530909/100000000000000000:ℚ) (2757956995209,2763307837033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (98901101827881447/1000000000000000000:ℚ) (332077460213,333783274797), powerIntervalFromScaled (62365102313948929/250000000000000000:ℚ) (1295890891522,1299881624358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6788246222235,6800603538352), powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016)⟩,⟨powerIntervalFromScaled (577270185681681447/1000000000000000000:ℚ) (4454737449564,4460161141466), powerIntervalFromScaled (177071745177498929/250000000000000000:ℚ) (6019400624697,6024000057865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9964054061241,9964222519267), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291)⟩,⟨powerIntervalFromScaled (230590990254181447/1000000000000000000:ℚ) (1154240385425,1157996588821), powerIntervalFromScaled (97676549202348929/250000000000000000:ℚ) (2507996093841,2513221241574)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510)⟩,⟨powerIntervalFromScaled (18794354394032217/250000000000000000:ℚ) (221788973974,223063702744), powerIntervalFromScaled (3737581557270421/15625000000000000:ℚ) (1218254265971,1222119521247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016), powerIntervalFromScaled (232871063/256974720:ℚ) (8107547734820,8115537018705)⟩,⟨powerIntervalFromScaled (143441486289157217/250000000000000000:ℚ) (4414997003447,4420431915905), powerIntervalFromScaled (11210268218789171/15625000000000000:ℚ) (6134444088119,6138956539071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291), powerIntervalFromScaled (371798021/342632960:ℚ) (11890858842405,11900576568546)⟩,⟨powerIntervalFromScaled (48815497543132217/250000000000000000:ℚ) (903656599044,906931285371), powerIntervalFromScaled (11568361874606467/31250000000000000:ℚ) (2316579676088,2321683373100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694)⟩,⟨powerIntervalFromScaled (57926164711802381/1000000000000000000:ℚ) (151121111900,152077445871), powerIntervalFromScaled (235555225114349031/1000000000000000000:ℚ) (1190995370934,1194814824645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8107547734820,8115537018705), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8813948874672,8819174633920)⟩,⟨powerIntervalFromScaled (576866079689202381/1000000000000000000:ℚ) (4450148795779,4455573810594), powerIntervalFromScaled (733282155910549031/1000000000000000000:ℚ) (6334608172558,6338961585674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11890858842405,11900576568546), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882)⟩,⟨powerIntervalFromScaled (165037556193002381/1000000000000000000:ℚ) (705534182386,708354664302), powerIntervalFromScaled (354951045152049031/1000000000000000000:ℚ) (2177628392163,2182629106883)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393)⟩,⟨powerIntervalFromScaled (94659959701257401/1000000000000000000:ℚ) (311333531472,312963164032), powerIntervalFromScaled (95382835080815531/500000000000000000:ℚ) (873199614078,876409143415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8813948874672,8819174633920), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9178907797272,9182600653106)⟩,⟨powerIntervalFromScaled (623824609829957401/1000000000000000000:ℚ) (4993371443789,4998592308814), powerIntervalFromScaled (354006489438065531/500000000000000000:ℚ) (6015973920916,6020575894557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12921826422178,12937459868882), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13454317061287,13473160890305)⟩,⟨powerIntervalFromScaled (194768586110057401/1000000000000000000:ℚ) (900298077402,903565655704), powerIntervalFromScaled (148612612062765531/500000000000000000:ℚ) (1677031286094,1681543243313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094)⟩,⟨powerIntervalFromScaled (92666420582389217/1000000000000000000:ℚ) (301732177867,303325850824), powerIntervalFromScaled (4808766423166779/25000000000000000:ℚ) (883897713810,887130309429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9178907797272,9182600653106), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9551731667913,9553788544375)⟩,⟨powerIntervalFromScaled (632088284254289217/1000000000000000000:ℚ) (5091022037479,5096196481279), powerIntervalFromScaled (17984348039089279/25000000000000000:ℚ) (6158578578410,6163072368011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13454317061287,13473160890305), powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950)⟩,⟨powerIntervalFromScaled (185426499596789217/1000000000000000000:ℚ) (837471080254,840602128569), powerIntervalFromScaled (7295824879051779/25000000000000000:ℚ) (1632447768430,1636906143165)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773)⟩,⟨powerIntervalFromScaled (46185976657778051/500000000000000000:ℚ) (300322145094,301910498592), powerIntervalFromScaled (97819549768125337/500000000000000000:ℚ) (906226222388,909506334391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9551731667913,9553788544375), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932439622450,9932755738477)⟩,⟨powerIntervalFromScaled (321041678522578051/500000000000000000:ℚ) (5209939086055,5215053199841), powerIntervalFromScaled (366224093983525337/500000000000000000:ℚ) (6324008310849,6328370387104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (13998180370508,14020406390950), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14553441889317,14579224459175)⟩,⟨powerIntervalFromScaled (88718242487678051/500000000000000000:ℚ) (784906436307,787917812465), powerIntervalFromScaled (143901658853775337/500000000000000000:ℚ) (1599382366799,1603799819938)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979)⟩,⟨powerIntervalFromScaled (93790213544230871/1000000000000000000:ℚ) (307132778316,308746733805), powerIntervalFromScaled (50160731431573721/250000000000000000:ℚ) (940542661280,943894190285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932439622450,9932755738477), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10319519384348,10321050490853)⟩,⟨powerIntervalFromScaled (653670228856830871/1000000000000000000:ℚ) (5348891093351,5353929547147), powerIntervalFromScaled (186811809644923721/250000000000000000:ℚ) (6512948989501,6517152682833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14553441889317,14579224459175), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347)⟩,⟨powerIntervalFromScaled (170811004507430871/1000000000000000000:ℚ) (742155686917,745065832749), powerIntervalFromScaled (71286752973248721/250000000000000000:ℚ) (1577705057707,1582095125469)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516)⟩,⟨powerIntervalFromScaled (48467142974755069/500000000000000000:ℚ) (322404225171,324074766058), powerIntervalFromScaled (207373579655293339/1000000000000000000:ℚ) (987341300494,990787193211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10319519384348,10321050490853), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10714096358686,10717582807519)⟩,⟨powerIntervalFromScaled (333486267124605069/500000000000000000:ℚ) (5509852871316,5514796902620), powerIntervalFromScaled (763935172578693339/1000000000000000000:ℚ) (6728131645948,6732144933383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15120126744289,15149642734347), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987)⟩,⟨powerIntervalFromScaled (82780986401205069/500000000000000000:ℚ) (708836019266,711664700831), powerIntervalFromScaled (283874436584593339/1000000000000000000:ℚ) (1567353600423,1571730433049)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516), powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868)⟩,⟨powerIntervalFromScaled (101816730936286437/1000000000000000000:ℚ) (346584641429,348342562847), powerIntervalFromScaled (53960515022143507/250000000000000000:ℚ) (1047247474033,1050809298661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10714096358686,10717582807519), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11116503275003,11122054821084)⟩,⟨powerIntervalFromScaled (682034151314686437/1000000000000000000:ℚ) (5693938638514,5698766024944), powerIntervalFromScaled (195602964283468507/250000000000000000:ℚ) (6968978323204,6972766238017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15698259663098,15731688421987), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154)⟩,⟨powerIntervalFromScaled (161700802607686437/1000000000000000000:ℚ) (684641470205,687409523042), powerIntervalFromScaled (70998881673168507/250000000000000000:ℚ) (1568337638235,1572715733450)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422)⟩,⟨powerIntervalFromScaled (108449625783040637/1000000000000000000:ℚ) (380318063408,382193664799), powerIntervalFromScaled (56514738553866903/250000000000000000:ℚ) (1121009557120,1124707057493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11116503275003,11122054821084), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11526756492248,11534484503717)⟩,⟨powerIntervalFromScaled (698866872053540637/1000000000000000000:ℚ) (5901951170937,5906635994254), powerIntervalFromScaled (200663999360466903/250000000000000000:ℚ) (7235960362367,7239483840020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16287864987810,16325388308154), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104)⟩,⟨powerIntervalFromScaled (159238445114840637/1000000000000000000:ℚ) (669353350447,672082430801), powerIntervalFromScaled (71379956540291903/250000000000000000:ℚ) (1580741759310,1585135690285)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464)⟩,⟨powerIntervalFromScaled (23368920220839753/200000000000000000:ℚ) (424425442230,426448147895), powerIntervalFromScaled (238034467742755777/1000000000000000000:ℚ) (1209489327713,1213339957042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11526756492248,11534484503717), powerIntervalFromScaled (232871063/214145600:ℚ) (11944872123002,11954889559972)⟩,⟨powerIntervalFromScaled (143496410010679753/200000000000000000:ℚ) (6134757216621,6139269426368), powerIntervalFromScaled (824677536806955777/1000000000000000000:ℚ) (7530010186421,7533225298381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16888966687509,16930768773104), powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276)⟩,⟨powerIntervalFromScaled (31637085124599753/200000000000000000:ℚ) (662849298585,665561639769), powerIntervalFromScaled (288456517280855777/1000000000000000000:ℚ) (1604727437436,1609151574845)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986)⟩,⟨powerIntervalFromScaled (63506436656207219/500000000000000000:ℚ) (479881945697,482079851636), powerIntervalFromScaled (50355690358820187/200000000000000000:ℚ) (1313651430248,1317669867014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11944872123002,11954889559972), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12370866041266,12383287435212)⟩,⟨powerIntervalFromScaled (368945316294907219/500000000000000000:ℚ) (6393285092971,6397590068962), powerIntervalFromScaled (169697214315980187/200000000000000000:ℚ) (7852113442264,7854970979723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17501588370293,17547855804276), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657)⟩,⟨powerIntervalFromScaled (79275937622657219/500000000000000000:ℚ) (665110391799,667828563121), powerIntervalFromScaled (58562889370160187/200000000000000000:ℚ) (1640533823466,1645002051124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299)⟩,⟨powerIntervalFromScaled (138965273648617743/1000000000000000000:ℚ) (547793405376,550192761518), powerIntervalFromScaled (133650213527086723/500000000000000000:ℚ) (1434552576723,1438750226506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12370866041266,12383287435212), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12804753889886,12819695323628)⟩,⟨powerIntervalFromScaled (760103189315717743/1000000000000000000:ℚ) (6678522041781,6682580156590), powerIntervalFromScaled (437045437483536723/500000000000000000:ℚ) (8203306503303,8205751562915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18125753294700,18176675008657), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557)⟩,⟨powerIntervalFromScaled (160347559222817743/1000000000000000000:ℚ) (676225845593,678972509781), powerIntervalFromScaled (149301074811836723/500000000000000000:ℚ) (1688477412548,1693002836250)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469)⟩,⟨powerIntervalFromScaled (152712274249956061/1000000000000000000:ℚ) (629374038671,631998681913), powerIntervalFromScaled (4447025086259857/15625000000000000:ℚ) (1573330991137,1577715478841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12804753889886,12819695323628), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13246551087631,13264130175888)⟩,⟨powerIntervalFromScaled (784129938008056061/1000000000000000000:ℚ) (6991511415770,6995277598290), powerIntervalFromScaled (14085951851034857/15625000000000000:ℚ) (8584673899567,8586645472028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18761484380578,18817251624557), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830)⟩,⟨powerIntervalFromScaled (163581902313856061/1000000000000000000:ℚ) (696395020920,699192685121), powerIntervalFromScaled (4778560459328607/15625000000000000:ℚ) (1748950664274,1753545313575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (151857455086412769/500000000000000000:ℚ) (1731196459113,1735771116234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13246551087631,13264130175888), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (404990383880724017/500000000000000000:ℚ) (7333349763082,7336773064175), powerIntervalFromScaled (465362445618562769/500000000000000000:ℚ) (8997345720279,8998776282526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19408804219455,19469610532830), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (157249789027362769/500000000000000000:ℚ) (1822419696896,1827094219876)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T12Pack4Fast.wy smallRowParametersB2T12Pack4Fast.wz smallRowParametersB2T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7574851273129/8000000000000:ℚ),(5524659273129/8000000000000:ℚ),(-230639/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830)⟩,⟨powerIntervalFromScaled (190365893045876071/250000000000000000:ℚ) (6696120349943,6700162626068), powerIntervalFromScaled (188656086122779081/200000000000000000:ℚ) (9176539734292,9177726438225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005), powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098)⟩,⟨powerIntervalFromScaled (200673770689176071/250000000000000000:ℚ) (7236478928392,7240001877833), powerIntervalFromScaled (192707025106859081/200000000000000000:ℚ) (9467992513812,9468771404092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662)⟩,⟨powerIntervalFromScaled (158177430425076071/250000000000000000:ℚ) (5098389943221,5103560769480), powerIntervalFromScaled (168528232401979081/200000000000000000:ℚ) (7772638292435,7775585934907)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223)⟩,⟨powerIntervalFromScaled (838868801155783611/1000000000000000000:ℚ) (7721482055148,7724487050684), powerIntervalFromScaled (1448959995576639/1562500000000000:ℚ) (8949150799431,8950646037529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098), powerIntervalFromScaled (1401204777/4282912000:ℚ) (925644096715,936044317652)⟩,⟨powerIntervalFromScaled (893112543912883611/1000000000000000000:ℚ) (8467373774130,8469493745826), powerIntervalFromScaled (1512941106797889/1562500000000000:ℚ) (9536722927988,9537403667529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838)⟩,⟨powerIntervalFromScaled (698412359594283611/1000000000000000000:ℚ) (5896303114129,5900991955781), powerIntervalFromScaled (2497064368450153/3125000000000000:ℚ) (7188309233184,7191881009419)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749)⟩,⟨powerIntervalFromScaled (860886693724291117/1000000000000000000:ℚ) (8021584151585,8024245528838), powerIntervalFromScaled (905528032913197991/1000000000000000000:ℚ) (8641171147402,8643070382307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (925644096715,936044317652), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1084670809899,1096041681751)⟩,⟨powerIntervalFromScaled (922306506124091117/1000000000000000000:ℚ) (8877833677378,8879423904256), powerIntervalFromScaled (959484667169797991/1000000000000000000:ℚ) (9409475501349,9410337366419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579)⟩,⟨powerIntervalFromScaled (715115523641291117/1000000000000000000:ℚ) (6105000962796,6109535986476), powerIntervalFromScaled (765430901978497991/1000000000000000000:ℚ) (6747527556332,6751523167811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788)⟩,⟨powerIntervalFromScaled (85509432930065097/100000000000000000:ℚ) (7942279580845,7945033429054), powerIntervalFromScaled (899227206746634071/1000000000000000000:ℚ) (8552828021127,8554840122175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1084670809899,1096041681751), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842)⟩,⟨powerIntervalFromScaled (92414059359525097/100000000000000000:ℚ) (8903827735006,8905383439199), powerIntervalFromScaled (960365400519034071/1000000000000000000:ℚ) (9422189569848,9423033453258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579), powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227)⟩,⟨powerIntervalFromScaled (70437586485675097/100000000000000000:ℚ) (5970546989775,5975182363825), powerIntervalFromScaled (753750399372734071/1000000000000000000:ℚ) (6596537333843,6600668313944)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101)⟩,⟨powerIntervalFromScaled (211313349839652167/250000000000000000:ℚ) (7808125710190,7811033268966), powerIntervalFromScaled (444457214388984799/500000000000000000:ℚ) (8408863317648,8411056401542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1443141685490,1456316861248)⟩,⟨powerIntervalFromScaled (230594793760977167/250000000000000000:ℚ) (8878863132077,8880451993910), powerIntervalFromScaled (478844881551384799/500000000000000000:ℚ) (9383581710571,9384480117684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227), powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640)⟩,⟨powerIntervalFromScaled (172490413626177167/250000000000000000:ℚ) (5791605745657,5796367593259), powerIntervalFromScaled (369211576496884799/500000000000000000:ℚ) (6400076518838,6404375836162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558)⟩,⟨powerIntervalFromScaled (831382359152782431/1000000000000000000:ℚ) (7620281172459,7623398123888), powerIntervalFromScaled (874612783529191743/1000000000000000000:ℚ) (8210516028344,8212952380248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1443141685490,1456316861248), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374)⟩,⟨powerIntervalFromScaled (917043283771182431/1000000000000000000:ℚ) (8803374765380,8805063246874), powerIntervalFromScaled (951483781270791743/1000000000000000000:ℚ) (9294228942673,9295252620540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356)⟩,⟨powerIntervalFromScaled (671897449572982431/1000000000000000000:ℚ) (5569832564869,5574739591481), powerIntervalFromScaled (719479393056391743/1000000000000000000:ℚ) (6159907485566,6164400243490)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2800770699657,2817555603499)⟩,⟨powerIntervalFromScaled (162700806127386319/200000000000000000:ℚ) (7380343117482,7383717383321), powerIntervalFromScaled (428175634442979961/500000000000000000:ℚ) (7959467162705,7962201070411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1856279444131,1871013644889)⟩,⟨powerIntervalFromScaled (181631645299586319/200000000000000000:ℚ) (8678134760234,8679986367288), powerIntervalFromScaled (470889643225079961/500000000000000000:ℚ) (9155055683075,9156271903300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356), powerIntervalFromScaled (5846867433/8565824000:ℚ) (4433515525814,4450478349754)⟩,⟨powerIntervalFromScaled (130042351202286319/200000000000000000:ℚ) (5307293770884,5312355450424), powerIntervalFromScaled (348477374439129961/500000000000000000:ℚ) (5878201626465,5882903291644)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2800770699657,2817555603499), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607)⟩,⟨powerIntervalFromScaled (395823307032710393/500000000000000000:ℚ) (7090368255299,7094037808770), powerIntervalFromScaled (834166467164474469/1000000000000000000:ℚ) (7657866442474,7660942048691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1856279444131,1871013644889), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146)⟩,⟨powerIntervalFromScaled (447877300355760393/500000000000000000:ℚ) (8504263563024,8506337126209), powerIntervalFromScaled (928615592717074469/1000000000000000000:ℚ) (8967352881453,8968823738735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/8565824000:ℚ) (4433515525814,4450478349754), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044)⟩,⟨powerIntervalFromScaled (312469045160860393/500000000000000000:ℚ) (5006493909471,5011708702157), powerIntervalFromScaled (670891984548774469/1000000000000000000:ℚ) (5557570277150,5562484948359)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (407695684193712769/500000000000000000:ℚ) (7405556010188,7408903782034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (459664163182862769/500000000000000000:ℚ) (8835676617683,8837322590005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (324314937887862769/500000000000000000:ℚ) (5288302183293,5293374303928)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315)⟩,⟨powerIntervalFromScaled (558703932537/2000000000000:ℚ) (1530743943571,1535073136907), powerIntervalFromScaled (181849297425372833/250000000000000000:ℚ) (6259931086507,6264344961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679)⟩,⟨powerIntervalFromScaled (5336001603321/10000000000000:ℚ) (3967749360917,3973272239645), powerIntervalFromScaled (218500607042697833/250000000000000000:ℚ) (8202084920734,8204531454838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114)⟩,⟨powerIntervalFromScaled (518081680443/5000000000000:ℚ) (355637530458,357427500799), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (134857870150998929/250000000000000000:ℚ) (4031727217491,4037241972782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (219202090714165929/1000000000000000000:ℚ) (1071327805883,1074934758393), powerIntervalFromScaled (198619801253448929/250000000000000000:ℚ) (7127736796307,7131369282143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90788076042648929/250000000000000000:ℚ) (2252078491997,2257135992740)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16644332811793,16684381069850)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70779614989467783/250000000000000000:ℚ) (1561214640254,1565583575132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758)⟩,⟨powerIntervalFromScaled (48544194987832217/250000000000000000:ℚ) (896275039558,899534078567), powerIntervalFromScaled (576842978017349031/1000000000000000000:ℚ) (4449886520371,4455311610586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (101353030022717783/250000000000000000:ℚ) (2648148617185,2653448634433)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16644332811793,16684381069850), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18286678792215,18338817203557)⟩,⟨powerIntervalFromScaled (679214497213221/25000000000000000:ℚ) (49592872909,49990455864), powerIntervalFromScaled (291797045215142599/1000000000000000000:ℚ) (1632151824613,1636609837595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199)⟩,⟨powerIntervalFromScaled (229657957620657401/1000000000000000000:ℚ) (1147373582974,1151117775610), powerIntervalFromScaled (11177489650464279/25000000000000000:ℚ) (3058444615937,3063901618058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369)⟩,⟨powerIntervalFromScaled (3714388111953221/25000000000000000:ℚ) (604444405924,607002000972), powerIntervalFromScaled (398542570596342599/1000000000000000000:ℚ) (2582375518293,2587641827393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18286678792215,18338817203557), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461)⟩,⟨powerIntervalFromScaled (22044169599201279/250000000000000000:ℚ) (280465264457,281977621837), powerIntervalFromScaled (186143469176621949/500000000000000000:ℚ) (2335939910914,2341056942724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199), powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767)⟩,⟨powerIntervalFromScaled (97696179158078051/500000000000000000:ℚ) (904544663117,907821225807), powerIntervalFromScaled (107434656229673721/250000000000000000:ℚ) (2885277523575,2890679070491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570)⟩,⟨powerIntervalFromScaled (48526197553076279/250000000000000000:ℚ) (895786054756,899044053994), powerIntervalFromScaled (230785487482071949/500000000000000000:ℚ) (3205239019193,3210731434716)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21817335108137,21897766654705)⟩,⟨powerIntervalFromScaled (36816460533056493/250000000000000000:ℚ) (596619330125,599155562695), powerIntervalFromScaled (225522925234694931/500000000000000000:ℚ) (3098255608019,3103723241552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872)⟩,⟨powerIntervalFromScaled (82466430806955069/500000000000000000:ℚ) (704875595294,707694438916), powerIntervalFromScaled (104079447634243507/250000000000000000:ℚ) (2753648145982,2758997119278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725)⟩,⟨powerIntervalFromScaled (58957822772731493/250000000000000000:ℚ) (1193050168072,1196873106848), powerIntervalFromScaled (260469650935694931/500000000000000000:ℚ) (3829976809233,3835511877672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21817335108137,21897766654705), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442)⟩,⟨powerIntervalFromScaled (204380324781944223/1000000000000000000:ℚ) (966439122600,969843291659), powerIntervalFromScaled (528003257418959363/1000000000000000000:ℚ) (3906652753415,3912181941168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379)⟩,⟨powerIntervalFromScaled (138360235187340637/1000000000000000000:ℚ) (544286971144,546676251433), powerIntervalFromScaled (406902393235555777/1000000000000000000:ℚ) (2662487203936,2667794240921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725), powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221)⟩,⟨powerIntervalFromScaled (273684982783244223/1000000000000000000:ℚ) (1485262826588,1489530995108), powerIntervalFromScaled (576561995996859363/1000000000000000000:ℚ) (4446696902252,4452122907561)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24682157668585,24787571847221)⟩,⟨powerIntervalFromScaled (65534695539939813/200000000000000000:ℚ) (1935868536981,1940657694694), powerIntervalFromScaled (251268904305542781/500000000000000000:ℚ) (3632541636153,3638081100592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582)⟩,⟨powerIntervalFromScaled (94901599076407219/500000000000000000:ℚ) (866723677237,869919147856), powerIntervalFromScaled (66669665771700187/200000000000000000:ℚ) (1985410444441,1990246484568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712)⟩,⟨powerIntervalFromScaled (75161114356699813/200000000000000000:ℚ) (2368504232401,2373643149650), powerIntervalFromScaled (269847812430092781/500000000000000000:ℚ) (4034633012049,4040147361935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24682157668585,24787571847221), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233)⟩,⟨powerIntervalFromScaled (178519143882413277/500000000000000000:ℚ) (2196499971707,2201515438095), powerIntervalFromScaled (537241841144782257/1000000000000000000:ℚ) (4007665316912,4013183307933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307)⟩,⟨powerIntervalFromScaled (181601716847817743/1000000000000000000:ℚ) (812172402768,815246495528), powerIntervalFromScaled (164810436344286723/500000000000000000:ℚ) (1952824209902,1957629625593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098)⟩,⟨powerIntervalFromScaled (196931542743963277/500000000000000000:ℚ) (2537876067546,2543118144436), powerIntervalFromScaled (562507357831282257/1000000000000000000:ℚ) (4288092593137,4293559709490)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26696022718020,26819958630366)⟩,⟨powerIntervalFromScaled (12059054376677161/31250000000000000:ℚ) (2462627463731,2467825879972), powerIntervalFromScaled (571452907439743939/1000000000000000000:ℚ) (4388828211035,4394270218603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101)⟩,⟨powerIntervalFromScaled (174419431686756061/1000000000000000000:ℚ) (765343850203,768309351492), powerIntervalFromScaled (10216253437804089/31250000000000000:ℚ) (1929321803835,1934104624451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085)⟩,⟨powerIntervalFromScaled (6420694512152643/15625000000000000:ℚ) (2701308819805,2706634280979), powerIntervalFromScaled (584333042311643939/1000000000000000000:ℚ) (4535180924403,4540580275927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26696022718020,26819958630366), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (207111135900887231/500000000000000000:ℚ) (2733274093246,2738614093620), powerIntervalFromScaled (302582256819175983/500000000000000000:ℚ) (4775112116118,4780426266854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (162626339782062769/500000000000000000:ℚ) (1914857208600,1919625908999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (213491276420937231/500000000000000000:ℚ) (2858085949019,2863477390184), powerIntervalFromScaled (302582256819175983/500000000000000000:ℚ) (4775112116118,4780426266854)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (120138137/321218400:ℚ) (1230935846548,1243101568240)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (332295980713,337649635380)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (51018570345376279/250000000000000000:ℚ) (964310083076,967709964270), powerIntervalFromScaled (181506961130417783/250000000000000000:ℚ) (6242595574479,6247023294533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1230935846548,1243101568240), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (66478584860476279/250000000000000000:ℚ) (1423618193764,1427800287164), powerIntervalFromScaled (186741692079517783/250000000000000000:ℚ) (6509351657995,6513558444581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (332295980713,337649635380), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (92028636785226279/250000000000000000:ℚ) (2297512965426,2302603291696), powerIntervalFromScaled (209207688725392783/250000000000000000:ℚ) (7693889598759,7696925317900)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222)⟩,⟨powerIntervalFromScaled (126430557436076071/250000000000000000:ℚ) (3666468126666,3672007960924), powerIntervalFromScaled (624730793101418553/1000000000000000000:ℚ) (5004050057320,5009265984807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (713423611/1284873600:ℚ) (2855995142393,2872847637980)⟩,⟨powerIntervalFromScaled (145245908317126071/250000000000000000:ℚ) (4496974800235,4502385982060), powerIntervalFromScaled (686489892133318553/1000000000000000000:ℚ) (5748768001070,5753558902049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519)⟩,⟨powerIntervalFromScaled (169965762578651071/250000000000000000:ℚ) (5667283615621,5672128452935), powerIntervalFromScaled (788385032956918553/1000000000000000000:ℚ) (7047418387195,7051130178895)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162)⟩,⟨powerIntervalFromScaled (54223401733939091/100000000000000000:ℚ) (4062591503731,4068101792399), powerIntervalFromScaled (601328432147863913/1000000000000000000:ℚ) (4730631972345,4735963315417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2855995142393,2872847637980), powerIntervalFromScaled (2455702391/4282912000:ℚ) (3058228417604,3075286301394)⟩,⟨powerIntervalFromScaled (62469897711619091/100000000000000000:ℚ) (5003675008654,5008891110136), powerIntervalFromScaled (676544133444663913/1000000000000000000:ℚ) (5626614205789,5631485305559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723)⟩,⟨powerIntervalFromScaled (72094042728329091/100000000000000000:ℚ) (6178325500794,6182803915810), powerIntervalFromScaled (775215866108063913/1000000000000000000:ℚ) (6874854744904,6878732249877)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533)⟩,⟨powerIntervalFromScaled (108428881279771407/200000000000000000:ℚ) (4061603453017,4067113890154), powerIntervalFromScaled (119965539298119081/200000000000000000:ℚ) (4713266982198,4718604866723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (3058228417604,3075286301394), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005)⟩,⟨powerIntervalFromScaled (126428723150331407/200000000000000000:ℚ) (5091677921965,5096852044385), powerIntervalFromScaled (136454015941859081/200000000000000000:ℚ) (5696837590583,5701663067757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723), powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662)⟩,⟨powerIntervalFromScaled (145017403297191407/200000000000000000:ℚ) (6230693898456,6235131081682), powerIntervalFromScaled (155669877028739081/200000000000000000:ℚ) (6915790752035,6919629529171)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593)⟩,⟨powerIntervalFromScaled (538643478518783611/1000000000000000000:ℚ) (4023062562765,4028578508198), powerIntervalFromScaled (594923785108807863/1000000000000000000:ℚ) (4656666849507,4662025385599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3484788682879,3502078317290)⟩,⟨powerIntervalFromScaled (636509143949083611/1000000000000000000:ℚ) (5143510955316,5148659279312), powerIntervalFromScaled (684927408672407863/1000000000000000000:ℚ) (5729521955469,5734325753422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812)⟩,⟨powerIntervalFromScaled (725488559396883611/1000000000000000000:ℚ) (6235772611757,6240205761011), powerIntervalFromScaled (777751360803307863/1000000000000000000:ℚ) (6907972203508,6911818405653)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241)⟩,⟨powerIntervalFromScaled (547203823776133143/1000000000000000000:ℚ) (4117509018991,4123010489487), powerIntervalFromScaled (36016896814200363/62500000000000000:ℚ) (4443386994447,4448813945722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3484788682879,3502078317290), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3596053133407,3613361588267)⟩,⟨powerIntervalFromScaled (649127754373533143/1000000000000000000:ℚ) (5294277213573,5299346060329), powerIntervalFromScaled (42135714334625363/62500000000000000:ℚ) (5597597124756,5602486692406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194)⟩,⟨powerIntervalFromScaled (735873704180833143/1000000000000000000:ℚ) (6367583437857,6371909730367), powerIntervalFromScaled (47691920286556613/62500000000000000:ℚ) (6716930056915,6720953514349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157)⟩,⟨powerIntervalFromScaled (108551776522732937/200000000000000000:ℚ) (4068380217666,4073889629233), powerIntervalFromScaled (3571478570029681/6250000000000000:ℚ) (4388643566732,4394085623530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3596053133407,3613361588267), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061)⟩,⟨powerIntervalFromScaled (129764935184652937/200000000000000000:ℚ) (5290639718113,5295710559158), powerIntervalFromScaled (2104415515380153/3125000000000000:ℚ) (5588331600996,5593227018084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838)⟩,⟨powerIntervalFromScaled (146633722849112937/200000000000000000:ℚ) (6333164705853,6337519300267), powerIntervalFromScaled (2375303244907653/3125000000000000:ℚ) (6678442505079,6682500691314)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4927968085809,4944367696972)⟩,⟨powerIntervalFromScaled (537473904601991117/1000000000000000000:ℚ) (4010213269526,4015730928177), powerIntervalFromScaled (282881398353177073/500000000000000000:ℚ) (4324665207593,4330123615356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3824156372506,3841453399438)⟩,⟨powerIntervalFromScaled (647765334355391117/1000000000000000000:ℚ) (5277931979848,5283009758485), powerIntervalFromScaled (335949578177377073/500000000000000000:ℚ) (5569853387525,5574760401122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650)⟩,⟨powerIntervalFromScaled (729538062634191117/1000000000000000000:ℚ) (6287064770508,6291456831183), powerIntervalFromScaled (378099217015577073/500000000000000000:ℚ) (6628091529453,6632194645533)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4927968085809,4944367696972), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492)⟩,⟨powerIntervalFromScaled (265675869178072933/500000000000000000:ℚ) (3943168748506,3948694336925), powerIntervalFromScaled (559252268260397991/1000000000000000000:ℚ) (4251623590378,4257098923382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3824156372506,3841453399438), powerIntervalFromScaled (331943657/513949440:ℚ) (3941002144567,3958268328576)⟩,⟨powerIntervalFromScaled (322976375923872933/500000000000000000:ℚ) (5256211183038,5261300713203), powerIntervalFromScaled (669633439590697991/1000000000000000000:ℚ) (5542233730720,5547157905814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579)⟩,⟨powerIntervalFromScaled (362492217023722933/500000000000000000:ℚ) (6229396648851,6233834861472), powerIntervalFromScaled (751377635434097991/1000000000000000000:ℚ) (6565999445728,6570157176328)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5250976175172,5266880621587)⟩,⟨powerIntervalFromScaled (52439538942075097/100000000000000000:ℚ) (3867430162679,3872962644346), powerIntervalFromScaled (13797710338832797/25000000000000000:ℚ) (4169713085771,4175205151878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3941002144567,3958268328576), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4059715268693,4076933466151)⟩,⟨powerIntervalFromScaled (64339010496435097/100000000000000000:ℚ) (5225551142630,5230657030797), powerIntervalFromScaled (16665485817017797/25000000000000000:ℚ) (5505560510743,5510507152713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3298511196919,3315731694606)⟩,⟨powerIntervalFromScaled (71951028211885097/100000000000000000:ℚ) (6160296695295,6164789150979), powerIntervalFromScaled (18640939125030297/25000000000000000:ℚ) (6492311867921,6496533265954)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5250976175172,5266880621587), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003)⟩,⟨powerIntervalFromScaled (516608035358529061/1000000000000000000:ℚ) (3783204485043,3788742009408), powerIntervalFromScaled (543734863991734071/1000000000000000000:ℚ) (4079151290083,4084659036659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4059715268693,4076933466151), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (640080739822429061/1000000000000000000:ℚ) (5186042373873,5191168941918), powerIntervalFromScaled (662860954639634071/1000000000000000000:ℚ) (5459938348931,5464912427055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3298511196919,3315731694606), powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227)⟩,⟨powerIntervalFromScaled (713118343936129061/1000000000000000000:ℚ) (6079924913690,6084478993739), powerIntervalFromScaled (738981361817034071/1000000000000000000:ℚ) (6407198038929,6411491410910)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5755937247287,5770882957452)⟩,⟨powerIntervalFromScaled (122730641355877167/250000000000000000:ℚ) (3509654842498,3515188942783), powerIntervalFromScaled (270873113338684799/500000000000000000:ℚ) (4057214052958,4062725145295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098)⟩,⟨powerIntervalFromScaled (155901192664727167/250000000000000000:ℚ) (4990781924916,4996003982102), powerIntervalFromScaled (332686398751934799/500000000000000000:ℚ) (5490414787152,5495370600698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227), powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640)⟩,⟨powerIntervalFromScaled (172490413626177167/250000000000000000:ℚ) (5791605745657,5796367593259), powerIntervalFromScaled (369211576496884799/500000000000000000:ℚ) (6400076518838,6404375836162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5755937247287,5770882957452), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6106270143269,6120427532285)⟩,⟨powerIntervalFromScaled (470681726780082431/1000000000000000000:ℚ) (3298780669164,3304290342172), powerIntervalFromScaled (520204225091091743/1000000000000000000:ℚ) (3822025917017,3827561463865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848)⟩,⟨powerIntervalFromScaled (612912544423782431/1000000000000000000:ℚ) (4865357850676,4870635210978), powerIntervalFromScaled (653088709093391743/1000000000000000000:ℚ) (5341889496252,5346931893525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356)⟩,⟨powerIntervalFromScaled (671897449572982431/1000000000000000000:ℚ) (5569832564869,5574739591481), powerIntervalFromScaled (719479393056391743/1000000000000000000:ℚ) (6159907485566,6164400243490)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6106270143269,6120427532285), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298)⟩,⟨powerIntervalFromScaled (82008275611406319/200000000000000000:ℚ) (2692769835438,2698091316610), powerIntervalFromScaled (503616522803274469/1000000000000000000:ℚ) (3644022821057,3649562463802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848), powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787)⟩,⟨powerIntervalFromScaled (114478357881626319/200000000000000000:ℚ) (4399444337215,4404883494666), powerIntervalFromScaled (646102710398474469/1000000000000000000:ℚ) (5258007098122,5263095661760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044)⟩,⟨powerIntervalFromScaled (122908283896486319/200000000000000000:ℚ) (4884399071283,4889668345810), powerIntervalFromScaled (705136785201074469/1000000000000000000:ℚ) (5980041623121,5984670059017)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (221846256684712769/500000000000000000:ℚ) (3024206158927,3029653394263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (303209503524212769/500000000000000000:ℚ) (4789687145489,4794995526877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (324314937887862769/500000000000000000:ℚ) (5288302183293,5293374303928)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407)⟩,⟨powerIntervalFromScaled (2227486723593/10000000000000:ℚ) (1096934633905,1100588680184), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114)⟩,⟨powerIntervalFromScaled (518081680443/5000000000000:ℚ) (355637530458,357427500799), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835), powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246226186457634071/1000000000000000000:ℚ) (1271240579674,1275192252477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308)⟩,⟨powerIntervalFromScaled (129315125460265929/1000000000000000000:ℚ) (492737922928,494975019166), powerIntervalFromScaled (364147965203016389/1000000000000000000:ℚ) (2261171457944,2266235637774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12532427093010,12545778536777)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (244703725559016389/1000000000000000000:ℚ) (1259689464757,1263622587017)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436)⟩,⟨powerIntervalFromScaled (10720437216159091/100000000000000000:ℚ) (373908693450,375762296060), powerIntervalFromScaled (55938596202659081/200000000000000000:ℚ) (1533494798579,1537827616990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104)⟩,⟨powerIntervalFromScaled (25788721583980919/200000000000000000:ℚ) (490655973393,492886757700), powerIntervalFromScaled (26619620675610909/100000000000000000:ℚ) (1425839578389,1430024842373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12532427093010,12545778536777), powerIntervalFromScaled (14941994551/12848736000:ℚ) (13770893379959,13791693514480)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22376454583539081/200000000000000000:ℚ) (398165632571,400101640905)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (39175724677176071/250000000000000000:ℚ) (653726942221,656415643190), powerIntervalFromScaled (344300070772218553/1000000000000000000:ℚ) (2082146203483,2087068460194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (98901101827881447/1000000000000000000:ℚ) (332077460213,333783274797), powerIntervalFromScaled (62365102313948929/250000000000000000:ℚ) (1295890891522,1299881624358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/12848736000:ℚ) (13770893379959,13791693514480), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (188492619989018553/1000000000000000000:ℚ) (857930413534,861106677802)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808)⟩,⟨powerIntervalFromScaled (239165824409901103/1000000000000000000:ℚ) (1217959000222,1221823764342), powerIntervalFromScaled (85427045113417783/250000000000000000:ℚ) (2059119239997,2064021599644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336)⟩,⟨powerIntervalFromScaled (29832130123382217/250000000000000000:ℚ) (437770269279,439836083218), powerIntervalFromScaled (201202192463298897/1000000000000000000:ℚ) (944403464275,947762908666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (31832944913/25697472000:ℚ) (15744584435727,15778331143894)⟩,⟨powerIntervalFromScaled (84425886111101103/1000000000000000000:ℚ) (263085072366,264529173360), powerIntervalFromScaled (48128366840567783/250000000000000000:ℚ) (884998989326,888233948292)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144)⟩,⟨powerIntervalFromScaled (8184662180224783/31250000000000000:ℚ) (1392174060422,1396310709458), powerIntervalFromScaled (92138377869703889/250000000000000000:ℚ) (2301546121810,2306639296178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336), powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510)⟩,⟨powerIntervalFromScaled (27672177946146111/250000000000000000:ℚ) (391930154642,393845198476), powerIntervalFromScaled (6128248735318967/31250000000000000:ℚ) (909396994903,912683786748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/25697472000:ℚ) (15744584435727,15778331143894), powerIntervalFromScaled (649651937/513949440:ℚ) (16433570105277,16472121053357)⟩,⟨powerIntervalFromScaled (1777569001679579/15625000000000000:ℚ) (408062289617,410031270026), powerIntervalFromScaled (56595291025028889/250000000000000000:ℚ) (1123361848551,1127063552629)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426)⟩,⟨powerIntervalFromScaled (885517262604119/3125000000000000:ℚ) (1563220091568,1567591610445), powerIntervalFromScaled (394132151161397619/1000000000000000000:ℚ) (2540428017300,2545671515414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682)⟩,⟨powerIntervalFromScaled (103686448613002381/1000000000000000000:ℚ) (355991742226,357782959411), powerIntervalFromScaled (1204097932127387/6250000000000000:ℚ) (885961224131,889198246368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16433570105277,16472121053357), powerIntervalFromScaled (649651937/503872000:ℚ) (17138163667426,17181769602293)⟩,⟨powerIntervalFromScaled (222218182982997/1562500000000000:ℚ) (566776965512,569230288910), powerIntervalFromScaled (259393417148097619/1000000000000000000:ℚ) (1372538366391,1376646095768)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855)⟩,⟨powerIntervalFromScaled (162639505714418597/500000000000000000:ℚ) (1915085360532,1919854284926), powerIntervalFromScaled (385926910816945117/1000000000000000000:ℚ) (2462976576364,2468175203080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13758044507885,13778764563959)⟩,⟨powerIntervalFromScaled (121319212772654883/1000000000000000000:ℚ) (448560365075,450660584709), powerIntervalFromScaled (84556958051981403/500000000000000000:ℚ) (731329345571,734213274259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17138163667426,17181769602293), powerIntervalFromScaled (66914149511/51394944000:ℚ) (17496325038167,17542553669025)⟩,⟨powerIntervalFromScaled (95768602915468597/500000000000000000:ℚ) (878401991115,881622761889), powerIntervalFromScaled (255059697733945117/1000000000000000000:ℚ) (1338923969721,1342981205389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106)⟩,⟨powerIntervalFromScaled (335482940202950969/1000000000000000000:ℚ) (2004149350617,2009002635837), powerIntervalFromScaled (39729454729353703/100000000000000000:ℚ) (2570483240096,2575743187116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13758044507885,13778764563959), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694)⟩,⟨powerIntervalFromScaled (11947213034766297/100000000000000000:ℚ) (438545852149,440614152415), powerIntervalFromScaled (168232478604049031/1000000000000000000:ℚ) (725726492595,728596758669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66914149511/51394944000:ℚ) (17496325038167,17542553669025), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180)⟩,⟨powerIntervalFromScaled (205595574424150969/1000000000000000000:ℚ) (974908034773,978329190275), powerIntervalFromScaled (27040225840093703/100000000000000000:ℚ) (1459118794596,1463350938209)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278)⟩,⟨powerIntervalFromScaled (5396230660928967/15625000000000000:ℚ) (2091575449179,2096505742559), powerIntervalFromScaled (408335754687242599/1000000000000000000:ℚ) (2676301608801,2681615298937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14216786660910,14240400639765)⟩,⟨powerIntervalFromScaled (118044611164057401/1000000000000000000:ℚ) (430855948499,432899504727), powerIntervalFromScaled (163838239390963/976562500000000:ℚ) (722794543527,725657634039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180), powerIntervalFromScaled (4547563559/3426329600:ℚ) (18224399868836,18276066610960)⟩,⟨powerIntervalFromScaled (214284836377787/976562500000000:ℚ) (1072950758090,1076560722545), powerIntervalFromScaled (285521985955442599/1000000000000000000:ℚ) (1580759357035,1585153310373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159)⟩,⟨powerIntervalFromScaled (177452461621134469/500000000000000000:ℚ) (2177211975580,2182212362023), powerIntervalFromScaled (104762197458651023/250000000000000000:ℚ) (2780273440582,2785633798099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14216786660910,14240400639765), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393)⟩,⟨powerIntervalFromScaled (29259625385498977/250000000000000000:ℚ) (425462397864,427488475690), powerIntervalFromScaled (83864600126165531/500000000000000000:ℚ) (722533606490,725396057524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3426329600:ℚ) (18224399868836,18276066610960), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18594322376175,18648805448892)⟩,⟨powerIntervalFromScaled (116516060270134469/500000000000000000:ℚ) (1172268263301,1176055707237), powerIntervalFromScaled (75104331976976023/250000000000000000:ℚ) (1703604728821,1708147770759)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539)⟩,⟨powerIntervalFromScaled (364119905548167861/1000000000000000000:ℚ) (2260915039788,2265979032027), powerIntervalFromScaled (429431951562110783/1000000000000000000:ℚ) (2882247786986,2887648227063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14683485136112,14710115336338)⟩,⟨powerIntervalFromScaled (116455605057989217/1000000000000000000:ℚ) (422347586716,424363523715), powerIntervalFromScaled (168110618809632139/1000000000000000000:ℚ) (724952978739,727821353476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18594322376175,18648805448892), powerIntervalFromScaled (69512757259/51394944000:ℚ) (18968174246674,19025539104568)⟩,⟨powerIntervalFromScaled (246407574443767861/1000000000000000000:ℚ) (1272619046125,1276572922085), powerIntervalFromScaled (315086771765010783/1000000000000000000:ℚ) (1827429487769,1832109292701)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522)⟩,⟨powerIntervalFromScaled (9325055675740721/25000000000000000:ℚ) (2342548072257,2347669600176), powerIntervalFromScaled (87896715745337559/200000000000000000:ℚ) (2982080584156,2987515001580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14683485136112,14710115336338), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094)⟩,⟨powerIntervalFromScaled (23259536903222441/200000000000000000:ℚ) (421504973967,423518161740), powerIntervalFromScaled (4222904691989279/25000000000000000:ℚ) (730071284591,732952151139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (18968174246674,19025539104568), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369)⟩,⟨powerIntervalFromScaled (6488818084415721/25000000000000000:ℚ) (1373779103942,1377888673157), powerIntervalFromScaled (65905768622277559/200000000000000000:ℚ) (1952021855932,1956826507298)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20604959036235,20675344483438)⟩,⟨powerIntervalFromScaled (197030583255360111/500000000000000000:ℚ) (2539754684510,2544997808008), powerIntervalFromScaled (216087758725471949/500000000000000000:ℚ) (2909388687669,2914798872706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094), powerIntervalFromScaled (48865293/40309760:ℚ) (15038739095191,15067712597035)⟩,⟨powerIntervalFromScaled (64293835594678051/500000000000000000:ℚ) (488663989419,490888722067), powerIntervalFromScaled (78818360021589889/500000000000000000:ℚ) (659468254889,662171856467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369), powerIntervalFromScaled (140974470329/102789888000:ℚ) (19536329289114,19598140534173)⟩,⟨powerIntervalFromScaled (142488507885860111/500000000000000000:ℚ) (1576321001705,1580709305785), powerIntervalFromScaled (162227561262221949/500000000000000000:ℚ) (1907950921151,1912712821718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20604959036235,20675344483438), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822)⟩,⟨powerIntervalFromScaled (99591550264825911/250000000000000000:ℚ) (2580693844903,2585959259363), powerIntervalFromScaled (43683522004617717/100000000000000000:ℚ) (2955671464464,2961097390159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15038739095191,15067712597035), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15158154493841,15187924671069)⟩,⟨powerIntervalFromScaled (12893329212912283/100000000000000000:ℚ) (490598204993,492828813972), powerIntervalFromScaled (39563948261274089/250000000000000000:ℚ) (663283293126,665996754248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140974470329/102789888000:ℚ) (19536329289114,19598140534173), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19727683761014,19791010347158)⟩,⟨powerIntervalFromScaled (72875806586800911/250000000000000000:ℚ) (1629733720972,1634188775107), powerIntervalFromScaled (33137527547977717/100000000000000000:ℚ) (1968140049473,1972959960119)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822), powerIntervalFromScaled (291352211413/205579776000:ℚ) (20943459063929,21016616112499)⟩,⟨powerIntervalFromScaled (201293693753921569/500000000000000000:ℚ) (2621038801811,2626325226993), powerIntervalFromScaled (441411004155511979/1000000000000000000:ℚ) (3001347920386,3006788310843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15158154493841,15187924671069), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15278068971555,15308643648984)⟩,⟨powerIntervalFromScaled (129386242195988021/1000000000000000000:ℚ) (493136776541,495375080483), powerIntervalFromScaled (79490821859878431/500000000000000000:ℚ) (667765321690,670490323843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19727683761014,19791010347158), powerIntervalFromScaled (47424591401/34263296000:ℚ) (19920023869721,19984882495244)⟩,⟨powerIntervalFromScaled (148985641498771569/500000000000000000:ℚ) (1683230037883,1687749302555), powerIntervalFromScaled (338237642430011979/1000000000000000000:ℚ) (2028415008111,2033290232842)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (20943459063929,21016616112499), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061)⟩,⟨powerIntervalFromScaled (203362275817274663/500000000000000000:ℚ) (2660774806360,2666081011132), powerIntervalFromScaled (111475669259827633/250000000000000000:ℚ) (3046402528124,3051856161252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15278068971555,15308643648984), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773)⟩,⟨powerIntervalFromScaled (32486681647372367/250000000000000000:ℚ) (496283834130,498531650116), powerIntervalFromScaled (79907228801425337/500000000000000000:ℚ) (672919735773,675657954230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47424591401/34263296000:ℚ) (19920023869721,19984882495244), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967)⟩,⟨powerIntervalFromScaled (152190516106874663/500000000000000000:ℚ) (1736787301952,1741368284115), powerIntervalFromScaled (86260513332477633/250000000000000000:ℚ) (2088753246522,2093681141228)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21284874383768,21360853259866)⟩,⟨powerIntervalFromScaled (410777521104993197/1000000000000000000:ℚ) (2699887479862,2705212281375), powerIntervalFromScaled (450310048044469129/1000000000000000000:ℚ) (3090820122587,3096285829267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15519396054053,15551603295637)⟩,⟨powerIntervalFromScaled (130614948378430871/1000000000000000000:ℚ) (500044199709,502303341996), powerIntervalFromScaled (160754418302506803/1000000000000000000:ℚ) (678752535003,681505637383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967), powerIntervalFromScaled (8445475181/6046464000:ℚ) (20307663161236,20375636180496)⟩,⟨powerIntervalFromScaled (310732322268893197/1000000000000000000:ℚ) (1790383504673,1795023758133), powerIntervalFromScaled (351788340107469129/1000000000000000000:ℚ) (2149132800699,2154110773375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21284874383768,21360853259866), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056)⟩,⟨powerIntervalFromScaled (207373062716098249/500000000000000000:ℚ) (2738362805794,2743705068638), powerIntervalFromScaled (454632928560659487/1000000000000000000:ℚ) (3134585893297,3140062556537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15519396054053,15551603295637), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15640809101969,15673844451995)⟩,⟨powerIntervalFromScaled (131391108545440513/1000000000000000000:ℚ) (504423383747,506695662457), powerIntervalFromScaled (80900853769651751/500000000000000000:ℚ) (685270318746,688039963537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6046464000:ℚ) (20307663161236,20375636180496), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20502963420471,20572518903658)⟩,⟨powerIntervalFromScaled (158512501589498249/500000000000000000:ℚ) (1843997246440,1848694372157), powerIntervalFromScaled (358476336620859487/1000000000000000000:ℚ) (2209532265079,2214557775984)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21629207665366,21708058867559)⟩,⟨powerIntervalFromScaled (418630195936998739/1000000000000000000:ℚ) (2776187122220,2781545757570), powerIntervalFromScaled (458871131977338213/1000000000000000000:ℚ) (3177685377196,3183171931271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15640809101969,15673844451995), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15762722115219,15796593487487)⟩,⟨powerIntervalFromScaled (132275406029861787/1000000000000000000:ℚ) (509427580357,511714800148), powerIntervalFromScaled (162956505185501261/1000000000000000000:ℚ) (692480280399,695268115469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20502963420471,20572518903658), powerIntervalFromScaled (144872381951/102789888000:ℚ) (20699251469409,20770406333951)⟩,⟨powerIntervalFromScaled (323258926664698739/1000000000000000000:ℚ) (1897607706155,1902359352472), powerIntervalFromScaled (365105878616538213/1000000000000000000:ℚ) (2269930766596,2275001328359)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21629207665366,21708058867559), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101)⟩,⟨powerIntervalFromScaled (105607391427976279/250000000000000000:ℚ) (2813347114679,2818721079425), powerIntervalFromScaled (57878059205261823/125000000000000000:ℚ) (3220104451854,3225599881435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15762722115219,15796593487487), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979)⟩,⟨powerIntervalFromScaled (16658504721263177/125000000000000000:ℚ) (515063661010,517367619706), powerIntervalFromScaled (41054747325698721/250000000000000000:ℚ) (700390200747,703197861821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (20699251469409,20770406333951), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570)⟩,⟨powerIntervalFromScaled (82358486529051279/250000000000000000:ℚ) (1951194613245,1955998476056), powerIntervalFromScaled (46459600461124323/125000000000000000:ℚ) (2330307940663,2335421118336)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21976461560546,22058235858212)⟩,⟨powerIntervalFromScaled (426144069584047203/1000000000000000000:ℚ) (2849829809457,2855218105326), powerIntervalFromScaled (233546385410044931/500000000000000000:ℚ) (3261829329053,3267332668322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16008048916132,16043616162571)⟩,⟨powerIntervalFromScaled (67184599372005069/500000000000000000:ℚ) (521339166871,523661654063), powerIntervalFromScaled (165589336178552797/1000000000000000000:ℚ) (709008440412,711837549522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21094793065836,21169197662423)⟩,⟨powerIntervalFromScaled (335549916556647203/1000000000000000000:ℚ) (2004738221827,2009592044686), powerIntervalFromScaled (189094475620594931/500000000000000000:ℚ) (2390643908907,2395797319969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21976461560546,22058235858212), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239)⟩,⟨powerIntervalFromScaled (429773544080135179/1000000000000000000:ℚ) (2885622567245,2891024239910), powerIntervalFromScaled (235537921327831303/500000000000000000:ℚ) (3302846548727,3308356880488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16008048916132,16043616162571), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16131463141240,16167890283598)⟩,⟨powerIntervalFromScaled (67789541004218697/500000000000000000:ℚ) (528262299876,530605095482), powerIntervalFromScaled (167067720361264821/1000000000000000000:ℚ) (718343931476,721196095386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21094793065836,21169197662423), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21294047672821,21370102728149)⟩,⟨powerIntervalFromScaled (341606694609135179/1000000000000000000:ℚ) (2058219286849,2063120861021), powerIntervalFromScaled (192321081223331303/500000000000000000:ℚ) (2450919258487,2456110572810)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22326638703589,22411387135348)⟩,⟨powerIntervalFromScaled (433317827392361131/1000000000000000000:ℚ) (2920713077164,2926127215339), powerIntervalFromScaled (474973510133623367/1000000000000000000:ℚ) (3343142973223,3348659427993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16131463141240,16167890283598), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16255378206581,16292673246638)⟩,⟨powerIntervalFromScaled (136897878737376633/1000000000000000000:ℚ) (535841912606,538206785395), powerIntervalFromScaled (168654314695638869/1000000000000000000:ℚ) (728406168346,731282976946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21294047672821,21370102728149), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21494292188532,21572014836142)⟩,⟨powerIntervalFromScaled (347604138462461131/1000000000000000000:ℚ) (2111619041960,2116566206431), powerIntervalFromScaled (391036280213023367/1000000000000000000:ℚ) (2511115022865,2516341962639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22326638703589,22411387135348), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536)⟩,⟨powerIntervalFromScaled (436776759345406661/1000000000000000000:ℚ) (2955089351121,2960515085651), powerIntervalFromScaled (478785596042902611/1000000000000000000:ℚ) (3382705781889,3388227536987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16255378206581,16292673246638), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516)⟩,⟨powerIntervalFromScaled (138325778259097389/1000000000000000000:ℚ) (544087497084,546476203154), powerIntervalFromScaled (170349290355393339/1000000000000000000:ℚ) (739205197901,742108222571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21494292188532,21572014836142), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562)⟩,⟨powerIntervalFromScaled (353542107839706661/1000000000000000000:ℚ) (2164919179016,2169909820456), powerIntervalFromScaled (397371149145502611/1000000000000000000:ℚ) (2571212663883,2576473003509)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22679741711482,22767515583641)⟩,⟨powerIntervalFromScaled (17193366459523/39062500000000:ℚ) (2988739718480,2994176221420), powerIntervalFromScaled (482511924941013563/1000000000000000000:ℚ) (3421522465948,3427048744569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16504711725210,16543766653310)⟩,⟨powerIntervalFromScaled (139862968092086437/1000000000000000000:ℚ) (553009172571,555423453792), powerIntervalFromScaled (215191021094889/1250000000000000:ℚ) (750751609021,753682400965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562), powerIntervalFromScaled (148770293573/102789888000:ℚ) (21897753042486,21978862489359)⟩,⟨powerIntervalFromScaled (449275579958361/1250000000000000:ℚ) (2218101829011,2223133881699), powerIntervalFromScaled (403646615512813563/1000000000000000000:ℚ) (2631194055054,2636485620998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22679741711482,22767515583641), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345)⟩,⟨powerIntervalFromScaled (8868758728829183/20000000000000000:ℚ) (3021652821052,3027099304732), powerIntervalFromScaled (486152323118942741/1000000000000000000:ℚ) (3459580823651,3465110893936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16504711725210,16543766653310), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16630130610410,16670077572357)⟩,⟨powerIntervalFromScaled (141509633979857259/1000000000000000000:ℚ) (562617672483,565059254888), powerIntervalFromScaled (3481301243714817/20000000000000000:ℚ) (763056521543,766016610094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (21897753042486,21978862489359), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22100970423850,22183799184292)⟩,⟨powerIntervalFromScaled (7304781390837183/20000000000000000:ℚ) (2271149544344,2276220990057), powerIntervalFromScaled (409862527213642741/1000000000000000000:ℚ) (2691041465944,2696362136571)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23035773184158,23126624069184)⟩,⟨powerIntervalFromScaled (446639869110792409/1000000000000000000:ℚ) (3053817608343,3059273324432), powerIntervalFromScaled (24485330928393409/50000000000000000:ℚ) (3496868955696,3502402129790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16630130610410,16670077572357), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16756051199674,16796898284255)⟩,⟨powerIntervalFromScaled (7163297996251591/50000000000000000:ℚ) (572924330524,575394922665), powerIntervalFromScaled (176086192636807591/1000000000000000000:ℚ) (776131574724,779122465621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22100970423850,22183799184292), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22305179800212,22389745220939)⟩,⟨powerIntervalFromScaled (370997788707192409/1000000000000000000:ℚ) (2324045282295,2329154150161), powerIntervalFromScaled (20800936687168409/50000000000000000:ℚ) (2750737547566,2756085252940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23035773184158,23126624069184), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559)⟩,⟨powerIntervalFromScaled (112438956353331493/250000000000000000:ℚ) (3085223333093,3090687571650), powerIntervalFromScaled (493174640946315963/1000000000000000000:ℚ) (3533375260902,3538910894003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16756051199674,16796898284255), powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868)⟩,⟨powerIntervalFromScaled (145132128222784037/1000000000000000000:ℚ) (583941066145,586442357400), powerIntervalFromScaled (44554093258768507/250000000000000000:ℚ) (789988915284,793012088914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22305179800212,22389745220939), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725)⟩,⟨powerIntervalFromScaled (94174121754681493/250000000000000000:ℚ) (2376772389581,2381916755908), powerIntervalFromScaled (422115086162915963/1000000000000000000:ℚ) (2810265318701,2815638040364)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23394735704735,23488715439737)⟩,⟨powerIntervalFromScaled (452785652871491067/1000000000000000000:ℚ) (3115859547063,3121331635578), powerIntervalFromScaled (496556221548459363/1000000000000000000:ℚ) (3569088432109,3574625921511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17009398346784,17052070029335)⟩,⟨powerIntervalFromScaled (147108319491740637/1000000000000000000:ℚ) (595680369426,598214028265), powerIntervalFromScaled (180455766668308933/1000000000000000000:ℚ) (804641185078,807698094696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22716576602276,22804667594931)⟩,⟨powerIntervalFromScaled (382335031419991067/1000000000000000000:ℚ) (2429314587952,2434492576026), powerIntervalFromScaled (428151437067859363/1000000000000000000:ℚ) (2869608153072,2875003923797)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23394735704735,23488715439737), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23575316910667,23670880591868)⟩,⟨powerIntervalFromScaled (22786460023012833/50000000000000000:ℚ) (3145716097058,3151195399489), powerIntervalFromScaled (249925596636839839/500000000000000000:ℚ) (3603997452318,3609536236446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17009398346784,17052070029335), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17136825331156,17180421532071)⟩,⟨powerIntervalFromScaled (74597356353010161/500000000000000000:ℚ) (608155285497,610722957703), powerIntervalFromScaled (9140226766742167/50000000000000000:ℚ) (820101508488,823193578403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22716576602276,22804667594931), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718)⟩,⟨powerIntervalFromScaled (19395664510717833/50000000000000000:ℚ) (2481655960693,2486865740546), powerIntervalFromScaled (217063820279339839/500000000000000000:ℚ) (2928749767298,2934166670823)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23575316910667,23670880591868), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23756631839739,23853792524983)⟩,⟨powerIntervalFromScaled (458586318580162743/1000000000000000000:ℚ) (3174783121187,3180269036991), powerIntervalFromScaled (503059390595693063/1000000000000000000:ℚ) (3638091591027,3643631148466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17136825331156,17180421532071), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17264754872652,17309283766772)⟩,⟨powerIntervalFromScaled (151391485225406937/1000000000000000000:ℚ) (621379398589,623982705440), powerIntervalFromScaled (185262839370937257/1000000000000000000:ℚ) (836383479574,839512103309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23131947557816,23223634141137)⟩,⟨powerIntervalFromScaled (393431133038962743/1000000000000000000:ℚ) (2533780939974,2539020728141), powerIntervalFromScaled (440043552211093063/1000000000000000000:ℚ) (2987674209570,2993110380315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23756631839739,23853792524983), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007)⟩,⟨powerIntervalFromScaled (115339214757933097/250000000000000000:ℚ) (3203051045349,3208543008498), powerIntervalFromScaled (506180649534192283/1000000000000000000:ℚ) (3671360400789,3676900249301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17264754872652,17309283766772), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422)⟩,⟨powerIntervalFromScaled (153698812824307717/1000000000000000000:ℚ) (635366815800,638007352208), powerIntervalFromScaled (46957709419241903/250000000000000000:ℚ) (853501149060,856667687489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23131947557816,23223634141137), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151)⟩,⟨powerIntervalFromScaled (99722107709858097/250000000000000000:ℚ) (2585674294999,2590942354241), powerIntervalFromScaled (445899029048592283/1000000000000000000:ℚ) (3046365849010,3051819471768)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24304982143369,24407012513996)⟩,⟨powerIntervalFromScaled (56044911007742259/125000000000000000:ℚ) (3071134897889,3076595373121), powerIntervalFromScaled (105546049069800247/200000000000000000:ℚ) (3903680294782,3909209752988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17651560952799,17698937188962)⟩,⟨powerIntervalFromScaled (28615457430879753/200000000000000000:ℚ) (571814268441,574281749670), powerIntervalFromScaled (25773759333782741/125000000000000000:ℚ) (979059645150,982489087129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472)⟩,⟨powerIntervalFromScaled (48575458614792259/125000000000000000:ℚ) (2488158683359,2493372296119), powerIntervalFromScaled (94599330979320247/200000000000000000:ℚ) (3322685484027,3328198922207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24304982143369,24407012513996), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377)⟩,⟨powerIntervalFromScaled (453145028305144223/1000000000000000000:ℚ) (3119499817199,3124972808240), powerIntervalFromScaled (21347451473731037/40000000000000000:ℚ) (3968691902238,3974214672493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17651560952799,17698937188962), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464)⟩,⟨powerIntervalFromScaled (5925756925920963/40000000000000000:ℚ) (601862069639,604412631897), powerIntervalFromScaled (212197090751855777/1000000000000000000:ℚ) (1021324341355,1024836650925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472), powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221)⟩,⟨powerIntervalFromScaled (398893258133544223/1000000000000000000:ℚ) (2585720346746,2590988430375), powerIntervalFromScaled (19384279613107037/40000000000000000:ℚ) (3443408740093,3448937276579)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25046407198856,25155115264452)⟩,⟨powerIntervalFromScaled (7149710154788939/15625000000000000:ℚ) (3164550275585,3170033909069), powerIntervalFromScaled (269646075167092781/500000000000000000:ℚ) (4030194745288,4035709713114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18174350956833,18225639386581)⟩,⟨powerIntervalFromScaled (76827718726457219/500000000000000000:ℚ) (635102947605,637742786021), powerIntervalFromScaled (3416344712892311/15625000000000000:ℚ) (1067330808007,1070930326900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548)⟩,⟨powerIntervalFromScaled (6389655655507689/15625000000000000:ℚ) (2682112374489,2687428831038), powerIntervalFromScaled (247986788121892781/500000000000000000:ℚ) (3562926858552,3568464066224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25046407198856,25155115264452), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502)⟩,⟨powerIntervalFromScaled (92333487201099813/200000000000000000:ℚ) (3206224876395,3211717495014), powerIntervalFromScaled (108909317434472539/200000000000000000:ℚ) (4088116534993,4093622863086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18174350956833,18225639386581), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986)⟩,⟨powerIntervalFromScaled (31922634215847461/200000000000000000:ℚ) (671672778487,674407805132), powerIntervalFromScaled (45107637639360187/200000000000000000:ℚ) (1117211050818,1120901747288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712)⟩,⟨powerIntervalFromScaled (83747362559199813/200000000000000000:ℚ) (2777227734354,2782586809125), powerIntervalFromScaled (101419065418672539/200000000000000000:ℚ) (3681128121396,3686667969035)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25799612096892,25915210922017)⟩,⟨powerIntervalFromScaled (465401889140692689/1000000000000000000:ℚ) (3244466565398,3249966711428), powerIntervalFromScaled (549448370523182257/1000000000000000000:ℚ) (4142389138470,4147886250325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18705208661267,18760542790515)⟩,⟨powerIntervalFromScaled (166018442627017743/1000000000000000000:ℚ) (711714068152,714549878018), powerIntervalFromScaled (232874651422207311/1000000000000000000:ℚ) (1171102645637,1174888082378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580)⟩,⟨powerIntervalFromScaled (428288861119892689/1000000000000000000:ℚ) (2870963778004,2876360053532), powerIntervalFromScaled (517971177679482257/1000000000000000000:ℚ) (3797904868195,3803441713924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25799612096892,25915210922017), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914)⟩,⟨powerIntervalFromScaled (234391865297763277/500000000000000000:ℚ) (3279222569907,3284728968556), powerIntervalFromScaled (553996294624213283/1000000000000000000:ℚ) (4192948515268,4198436078624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18705208661267,18760542790515), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299)⟩,⟨powerIntervalFromScaled (172872549037286717/1000000000000000000:ℚ) (755375413739,758317249852), powerIntervalFromScaled (120328306483486723/500000000000000000:ℚ) (1229148370015,1233031671740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098)⟩,⟨powerIntervalFromScaled (218796587392763277/500000000000000000:ℚ) (2963222006868,2968650396525), powerIntervalFromScaled (528600082442613283/1000000000000000000:ℚ) (3913153297467,3918681881907)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26564616610792,26687321296749)⟩,⟨powerIntervalFromScaled (471811899777073587/1000000000000000000:ℚ) (3310444347471,3315955890041), powerIntervalFromScaled (558189174078043939/1000000000000000000:ℚ) (4239734661961,4245212572078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19244147224809,19303661892907)⟩,⟨powerIntervalFromScaled (180176766306156061/1000000000000000000:ℚ) (802810993475,805863711330), powerIntervalFromScaled (248885215836426413/1000000000000000000:ℚ) (1291495848657,1295479669418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098), powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764)⟩,⟨powerIntervalFromScaled (446648838461973587/1000000000000000000:ℚ) (3053907862544,3059363603819), powerIntervalFromScaled (538981014779543939/1000000000000000000:ℚ) (4026773287354,4032288726530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26564616610792,26687321296749), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26951549837042,27077888746928)⟩,⟨powerIntervalFromScaled (231682301574399/488281250000000:ℚ) (3338087543517,3343603270402), powerIntervalFromScaled (562025843181543707/1000000000000000000:ℚ) (4282691564463,4288159927227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19244147224809,19303661892907), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469)⟩,⟨powerIntervalFromScaled (187932350164356293/1000000000000000000:ℚ) (854180088074,857348119571), powerIntervalFromScaled (8048799530435339/31250000000000000:ℚ) (1358297214865,1362383705212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085)⟩,⟨powerIntervalFromScaled (14232967283070911/31250000000000000:ℚ) (3142930538622,3148409186111), powerIntervalFromScaled (549112966397243707/1000000000000000000:ℚ) (4138668233304,4144166011339)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26951549837042,27077888746928), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (219887491851987231/500000000000000000:ℚ) (2984991035371,2990426367045), powerIntervalFromScaled (302582256819175983/500000000000000000:ℚ) (4775112116118,4780426266854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (151857455086412769/500000000000000000:ℚ) (1731196459113,1735771116234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (213491276420937231/500000000000000000:ℚ) (2858085949019,2863477390184), powerIntervalFromScaled (302582256819175983/500000000000000000:ℚ) (4775112116118,4780426266854)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T13Pack4Fast.wy smallRowParametersB2T13Pack4Fast.wz smallRowParametersB2T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7864020273129/8000000000000:ℚ),(4596196273129/8000000000000:ℚ),(-14309/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (31885837/160609200:ℚ) (319427548145,324634067977)⟩,⟨powerIntervalFromScaled (15971377407137231/500000000000000000:ℚ) (62934333300,63416135150), powerIntervalFromScaled (353838427278044931/500000000000000000:ℚ) (6011771159254,6016376244711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (85987307/3212184000:ℚ) (4475692877,4640704747)⟩,⟨powerIntervalFromScaled (223784643737231/500000000000000000:ℚ) (117781582,119810317), powerIntervalFromScaled (280297255306294931/500000000000000000:ℚ) (4266649555818,4272121560172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (3978399/2141456000:ℚ) (15239412,16228497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280297255306294931/500000000000000000:ℚ) (4266649555818,4272121560172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (319427548145,324634067977), powerIntervalFromScaled (12240313/200761500:ℚ) (25839776619,26572819288)⟩,⟨powerIntervalFromScaled (128057879311626279/250000000000000000:ℚ) (3736131014326,3741670131869), powerIntervalFromScaled (225630939942642783/250000000000000000:ℚ) (8599012302984,8600965569705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/3212184000:ℚ) (4475692877,4640704747), powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005)⟩,⟨powerIntervalFromScaled (122474974168701279/250000000000000000:ℚ) (3498900307770,3504433633707), powerIntervalFromScaled (217631105861892783/250000000000000000:ℚ) (8154094733607,8156598976700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (15239412,16228497), powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568)⟩,⟨powerIntervalFromScaled (117354553479626279/250000000000000000:ℚ) (3285756521096,3291264033117), powerIntervalFromScaled (217514707257917783/250000000000000000:ℚ) (8147677224450,8150189152579)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (25839776619,26572819288), powerIntervalFromScaled (306312941/1606092000:ℚ) (293252141923,298151668210)⟩,⟨powerIntervalFromScaled (209613307561376071/250000000000000000:ℚ) (7715853204223,7718864479413), powerIntervalFromScaled (197101788761559081/200000000000000000:ℚ) (9787466144650,9787782538280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005), powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098)⟩,⟨powerIntervalFromScaled (200673770689176071/250000000000000000:ℚ) (7236478928392,7240001877833), powerIntervalFromScaled (192707025106859081/200000000000000000:ℚ) (9467992513812,9468771404092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830)⟩,⟨powerIntervalFromScaled (190365893045876071/250000000000000000:ℚ) (6696120349943,6700162626068), powerIntervalFromScaled (188656086122779081/200000000000000000:ℚ) (9176539734292,9177726438225)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (293252141923,298151668210), powerIntervalFromScaled (1433642201/6424368000:ℚ) (409769924953,415962305405)⟩,⟨powerIntervalFromScaled (945120745137583611/1000000000000000000:ℚ) (9202899930047,9204050315259), powerIntervalFromScaled (982383826969307863/1000000000000000000:ℚ) (9741823627701,9742207068744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098), powerIntervalFromScaled (310303069/1027898880:ℚ) (779919886693,789317328850)⟩,⟨powerIntervalFromScaled (907785242793083611/1000000000000000000:ℚ) (8672889930578,8674748310056), powerIntervalFromScaled (946973071249907863/1000000000000000000:ℚ) (9229456636743,9230570317753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475)⟩,⟨powerIntervalFromScaled (860269969730583611/1000000000000000000:ℚ) (8013128436641,8015799729782), powerIntervalFromScaled (906025160068307863/1000000000000000000:ℚ) (8648153682866,8650043938902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (409769924953,415962305405), powerIntervalFromScaled (821016319/3212184000:ℚ) (547122315433,554637098084)⟩,⟨powerIntervalFromScaled (955000203391833143/1000000000000000000:ℚ) (9344824204496,9345777106568), powerIntervalFromScaled (775032254505507/781250000000000:ℚ) (9883091918064,9883266805295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (779919886693,789317328850), powerIntervalFromScaled (1401204777/4282912000:ℚ) (925644096715,936044317652)⟩,⟨powerIntervalFromScaled (916859481435033143/1000000000000000000:ℚ) (8800778144260,8802470035176), powerIntervalFromScaled (1492228577489139/1562500000000000:ℚ) (9345199868898,9346152243924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223)⟩,⟨powerIntervalFromScaled (862615738677933143/1000000000000000000:ℚ) (8045305794610,8047939282389), powerIntervalFromScaled (1418435453765389/1562500000000000:ℚ) (8673079010881,8674937146291)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (547122315433,554637098084), powerIntervalFromScaled (3492455713/12848736000:ℚ) (623729333102,631907432788)⟩,⟨powerIntervalFromScaled (968719931020391117/1000000000000000000:ℚ) (9543066910828,9543738553217), powerIntervalFromScaled (494052188675327073/500000000000000000:ℚ) (9825424544323,9825684934620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (925644096715,936044317652), powerIntervalFromScaled (17464109261/51394944000:ℚ) (1003486353257,1014376572277)⟩,⟨powerIntervalFromScaled (930473017071491117/1000000000000000000:ℚ) (8993762547781,8995197931891), powerIntervalFromScaled (475126099611227073/500000000000000000:ℚ) (9276529425141,9277577764593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1578392899837,1592133083895)⟩,⟨powerIntervalFromScaled (872697365909691117/1000000000000000000:ℚ) (8184066838124,8186535088880), powerIntervalFromScaled (448147782482927073/500000000000000000:ℚ) (8511823128156,8513887151446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (3492455713/12848736000:ℚ) (623729333102,631907432788), powerIntervalFromScaled (74016923/256974720:ℚ) (705681174518,714519565809)⟩,⟨powerIntervalFromScaled (485163814062222933/500000000000000000:ℚ) (9566384444023,9567022595089), powerIntervalFromScaled (989676143531097991/1000000000000000000:ℚ) (9848434619061,9848660953268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17464109261/51394944000:ℚ) (1003486353257,1014376572277), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1084670809899,1096041681751)⟩,⟨powerIntervalFromScaled (466087708265122933/500000000000000000:ℚ) (9017989854718,9019392594478), powerIntervalFromScaled (951700441515597991/1000000000000000000:ℚ) (9297343764871,9298363097464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1578392899837,1592133083895), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749)⟩,⟨powerIntervalFromScaled (435377802065222933/500000000000000000:ℚ) (8157281808485,8159782232200), powerIntervalFromScaled (894209786857597991/1000000000000000000:ℚ) (8482687817252,8484788552663)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (705681174518,714519565809), powerIntervalFromScaled (3909236587/12848736000:ℚ) (793018281210,802510796040)⟩,⟨powerIntervalFromScaled (97083237197545097/100000000000000000:ℚ) (9573708851130,9574336464404), powerIntervalFromScaled (24753788242140297/25000000000000000:ℚ) (9855397493446,9855613506314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1084670809899,1096041681751), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1169213376655,1181054288532)⟩,⟨powerIntervalFromScaled (93297802272625097/100000000000000000:ℚ) (9029419204042,9030806509702), powerIntervalFromScaled (23806314153687797/25000000000000000:ℚ) (9305282912670,9306291162813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1818209676055,1832819996965)⟩,⟨powerIntervalFromScaled (86780145188295097/100000000000000000:ℚ) (8116585693914,8119134746815), powerIntervalFromScaled (22277859309377797/25000000000000000:ℚ) (8439508409555,8441663276676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (793018281210,802510796040), powerIntervalFromScaled (257351689/803046000:ℚ) (885779157967,895916616093)⟩,⟨powerIntervalFromScaled (970234269049529061/1000000000000000000:ℚ) (9565029894617,9565669993581), powerIntervalFromScaled (989530653387934071/1000000000000000000:ℚ) (9846303972809,9846533463878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1169213376655,1181054288532), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842)⟩,⟨powerIntervalFromScaled (932883072674629061/1000000000000000000:ℚ) (9028066845289,9029455978297), powerIntervalFromScaled (951911143843434071/1000000000000000000:ℚ) (9300373253737,9301388358594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1818209676055,1832819996965), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788)⟩,⟨powerIntervalFromScaled (863836808380029061/1000000000000000000:ℚ) (8062071788267,8064685500886), powerIntervalFromScaled (887011513903434071/1000000000000000000:ℚ) (8382384656366,8384610626030)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (885779157967,895916616093), powerIntervalFromScaled (4326017461/12848736000:ℚ) (984000561926,994770889552)⟩,⟨powerIntervalFromScaled (242133443053377167/250000000000000000:ℚ) (9540368100467,9541043613674), powerIntervalFromScaled (987814044841363523/1000000000000000000:ℚ) (9821176071901,9821442741305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1348434066241,1361178316877)⟩,⟨powerIntervalFromScaled (232973257370252167/250000000000000000:ℚ) (9013969683280,9015377846674), powerIntervalFromScaled (950679013195063523/1000000000000000000:ℚ) (9282662100919,9283701901160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2076090777418,2091470558577)⟩,⟨powerIntervalFromScaled (214715951327752167/250000000000000000:ℚ) (7993859636445,7996553475692), powerIntervalFromScaled (881903678870263523/1000000000000000000:ℚ) (8311442710854,8313756167804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (984000561926,994770889552), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1087717664726,1099106002882)⟩,⟨powerIntervalFromScaled (96573168641850471/100000000000000000:ℚ) (9499774840001,9500508436260), powerIntervalFromScaled (492501327176584799/500000000000000000:ℚ) (9780067116341,9780394400670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1348434066241,1361178316877), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1443141685490,1456316861248)⟩,⟨powerIntervalFromScaled (93001060058190471/100000000000000000:ℚ) (8987185382308,8988629611705), powerIntervalFromScaled (474279651960834799/500000000000000000:ℚ) (9252217860930,9253299992104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2076090777418,2091470558577), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101)⟩,⟨powerIntervalFromScaled (85288482489660471/100000000000000000:ℚ) (7912095366158,7914884097792), powerIntervalFromScaled (437896816401984799/500000000000000000:ℚ) (8226835499081,8229252105101)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (13/64:ℚ) (335379100676,340767652159)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1087717664726,1099106002882), powerIntervalFromScaled (948559667/2569747200:ℚ) (1196964192638,1208952996658)⟩,⟨powerIntervalFromScaled (961829180342782431/1000000000000000000:ℚ) (9443332533939,9444146457535), powerIntervalFromScaled (245274466930817039/250000000000000000:ℚ) (9723061984817,9723472893021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1443141685490,1456316861248), powerIntervalFromScaled (21362020883/51394944000:ℚ) (1541266461633,1554857198979)⟩,⟨powerIntervalFromScaled (927238760110682431/1000000000000000000:ℚ) (8947792549049,8949289604229), powerIntervalFromScaled (236388866411717039/250000000000000000:ℚ) (9209130293372,9210272077884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101), powerIntervalFromScaled (52103442127/102789888000:ℚ) (2352183112201,2368219579414)⟩,⟨powerIntervalFromScaled (845902522067182431/1000000000000000000:ℚ) (7816952119219,7819849670714), powerIntervalFromScaled (217171116976317039/250000000000000000:ℚ) (8128743200554,8131277758086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (335379100676,340767652159), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (948559667/2569747200:ℚ) (1196964192638,1208952996658), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1311772548546,1324341679722)⟩,⟨powerIntervalFromScaled (956827804661481729/1000000000000000000:ℚ) (9371154986890,9372070892833), powerIntervalFromScaled (976101530555991743/1000000000000000000:ℚ) (9650277504302,9650794453631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21362020883/51394944000:ℚ) (1541266461633,1554857198979), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374)⟩,⟨powerIntervalFromScaled (923580776396281729/1000000000000000000:ℚ) (8895891004888,8897457261955), powerIntervalFromScaled (941671303656491743/1000000000000000000:ℚ) (9153510879011,9154729218678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52103442127/102789888000:ℚ) (2352183112201,2368219579414), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558)⟩,⟨powerIntervalFromScaled (837919851777881729/1000000000000000000:ℚ) (7708630594380,7711649918211), powerIntervalFromScaled (860579638599691743/1000000000000000000:ℚ) (8017373854954,8020040171233)⟩⟩]))

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1311772548546,1324341679722), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1558198367341,1571857778289)⟩,⟨powerIntervalFromScaled (187614762631586319/200000000000000000:ℚ) (9102092899557,9103381559792), powerIntervalFromScaled (487442122976379961/500000000000000000:ℚ) (9632571201506,9633113822991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1856279444131,1871013644889)⟩,⟨powerIntervalFromScaled (181631645299586319/200000000000000000:ℚ) (8678134760234,8679986367288), powerIntervalFromScaled (470889643225079961/500000000000000000:ℚ) (9155055683075,9156271903300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2800770699657,2817555603499)⟩,⟨powerIntervalFromScaled (162700806127386319/200000000000000000:ℚ) (7380343117482,7383717383321), powerIntervalFromScaled (428175634442979961/500000000000000000:ℚ) (7959467162705,7962201070411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1558198367341,1571857778289), powerIntervalFromScaled (144618763/321218400:ℚ) (1827231634556,1841871649665)⟩,⟨powerIntervalFromScaled (460734548429810393/500000000000000000:ℚ) (8865973390275,8867579330812), powerIntervalFromScaled (958423700396074469/1000000000000000000:ℚ) (9394166932386,9395050414295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1856279444131,1871013644889), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146)⟩,⟨powerIntervalFromScaled (447877300355760393/500000000000000000:ℚ) (8504263563024,8506337126209), powerIntervalFromScaled (928615592717074469/1000000000000000000:ℚ) (8967352881453,8968823738735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2800770699657,2817555603499), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607)⟩,⟨powerIntervalFromScaled (395823307032710393/500000000000000000:ℚ) (7090368255299,7094037808770), powerIntervalFromScaled (834166467164474469/1000000000000000000:ℚ) (7657866442474,7660942048691)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1827231634556,1841871649665), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (472483418272312769/500000000000000000:ℚ) (9200694454109,9201847882349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (459664163182862769/500000000000000000:ℚ) (8835676617683,8837322590005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (407695684193712769/500000000000000000:ℚ) (7405556010188,7408903782034)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (674132563/803046000:ℚ) (6888590993860,6900655562834)⟩,⟨powerIntervalFromScaled (2188122218583/5000000000000:ℚ) (2963533632189,2968962122915), powerIntervalFromScaled (218500607042697833/250000000000000000:ℚ) (8202084920734,8204531454838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679)⟩,⟨powerIntervalFromScaled (5336001603321/10000000000000:ℚ) (3967749360917,3973272239645), powerIntervalFromScaled (218500607042697833/250000000000000000:ℚ) (8202084920734,8204531454838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315)⟩,⟨powerIntervalFromScaled (558703932537/2000000000000:ℚ) (1530743943571,1535073136907), powerIntervalFromScaled (181849297425372833/250000000000000000:ℚ) (6259931086507,6264344961857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6888590993860,6900655562834), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174563125886873929/250000000000000000:ℚ) (5894317054694,5899007307404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (219202090714165929/1000000000000000000:ℚ) (1071327805883,1074934758393), powerIntervalFromScaled (198619801253448929/250000000000000000:ℚ) (7127736796307,7131369282143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (134857870150998929/250000000000000000:ℚ) (4031727217491,4037241972782)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (133775086410017783/250000000000000000:ℚ) (3984177170200,3989698110157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (193324312362373721/250000000000000000:ℚ) (6849828589921,6853729590737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (155581555554742783/250000000000000000:ℚ) (4975730245690,4980959192311)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23230254798585,23322797579787)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296774471488794931/500000000000000000:ℚ) (4640838029739,4646202156626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379)⟩,⟨powerIntervalFromScaled (12387863881605069/500000000000000000:ℚ) (43300380521,43656429546), powerIntervalFromScaled (539849483566255777/1000000000000000000:ℚ) (4036325888046,4041840000297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442)⟩,⟨powerIntervalFromScaled (23734149102944223/1000000000000000000:ℚ) (40648122442,40986260733), powerIntervalFromScaled (320793882421544931/500000000000000000:ℚ) (5204022034504,5209139247467)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23230254798585,23322797579787), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25429596209071,25541796638994)⟩,⟨powerIntervalFromScaled (105924000382413277/500000000000000000:ℚ) (1018852550082,1022360086940), powerIntervalFromScaled (288980143894192781/500000000000000000:ℚ) (4462577114048,4467998529319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307)⟩,⟨powerIntervalFromScaled (57874185640157219/500000000000000000:ℚ) (418578221740,420581840493), powerIntervalFromScaled (200776262036036723/500000000000000000:ℚ) (2611129305792,2616410657515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233)⟩,⟨powerIntervalFromScaled (129734641243063277/500000000000000000:ℚ) (1373129189709,1377237795404), powerIntervalFromScaled (301547593356142781/500000000000000000:ℚ) (4751101275661,4756424784779)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25429596209071,25541796638994), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (143789810453437231/500000000000000000:ℚ) (1597553191271,1601968350760), powerIntervalFromScaled (676263196446143939/1000000000000000000:ℚ) (5623175966185,5628049265993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (200161901277562769/500000000000000000:ℚ) (2599379126020,2604654388504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (156243023754137231/500000000000000000:ℚ) (1805274271157,1809930559933), powerIntervalFromScaled (676263196446143939/1000000000000000000:ℚ) (5623175966185,5628049265993)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (322836769/535364000:ℚ) (3404952468054,3422218348051)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171110917402662769/500000000000000000:ℚ) (2063676142396,2068582470200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (120138137/321218400:ℚ) (1230935846548,1243101568240)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3404952468054,3422218348051), powerIntervalFromScaled (120138137/160609200:ℚ) (5388021374138,5403687247463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132391276541867783/250000000000000000:ℚ) (3923671541754,3929199115596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1230935846548,1243101568240), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (66478584860476279/250000000000000000:ℚ) (1423618193764,1427800287164), powerIntervalFromScaled (186741692079517783/250000000000000000:ℚ) (6509351657995,6513558444581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (51018570345376279/250000000000000000:ℚ) (964310083076,967709964270), powerIntervalFromScaled (181506961130417783/250000000000000000:ℚ) (6242595574479,6247023294533)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5388021374138,5403687247463), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5959419007422,5973918624551)⟩,⟨powerIntervalFromScaled (67719133652851071/250000000000000000:ℚ) (1462886786611,1467124165530), powerIntervalFromScaled (395034655002918553/1000000000000000000:ℚ) (2548993803084,2554242043434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (713423611/1284873600:ℚ) (2855995142393,2872847637980)⟩,⟨powerIntervalFromScaled (145245908317126071/250000000000000000:ℚ) (4496974800235,4502385982060), powerIntervalFromScaled (686489892133318553/1000000000000000000:ℚ) (5748768001070,5753558902049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222)⟩,⟨powerIntervalFromScaled (126430557436076071/250000000000000000:ℚ) (3666468126666,3672007960924), powerIntervalFromScaled (624730793101418553/1000000000000000000:ℚ) (5004050057320,5009265984807)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5959419007422,5973918624551), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6256596658909,6270386589410)⟩,⟨powerIntervalFromScaled (30518894831459091/100000000000000000:ℚ) (1743575987737,1748164613649), powerIntervalFromScaled (366201746941763913/1000000000000000000:ℚ) (2279964858176,2285042668126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2855995142393,2872847637980), powerIntervalFromScaled (2455702391/4282912000:ℚ) (3058228417604,3075286301394)⟩,⟨powerIntervalFromScaled (62469897711619091/100000000000000000:ℚ) (5003675008654,5008891110136), powerIntervalFromScaled (676544133444663913/1000000000000000000:ℚ) (5626614205789,5631485305559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162)⟩,⟨powerIntervalFromScaled (54223401733939091/100000000000000000:ℚ) (4062591503731,4068101792399), powerIntervalFromScaled (601328432147863913/1000000000000000000:ℚ) (4730631972345,4735963315417)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6256596658909,6270386589410), powerIntervalFromScaled (878544601/1070728000:ℚ) (6561457404145,6574450612171)⟩,⟨powerIntervalFromScaled (60640126127011407/200000000000000000:ℚ) (1726884002957,1731453762726), powerIntervalFromScaled (72486651115759081/200000000000000000:ℚ) (2245519021778,2250571670059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (3058228417604,3075286301394), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005)⟩,⟨powerIntervalFromScaled (126428723150331407/200000000000000000:ℚ) (5091677921965,5096852044385), powerIntervalFromScaled (136454015941859081/200000000000000000:ℚ) (5696837590583,5701663067757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533)⟩,⟨powerIntervalFromScaled (108428881279771407/200000000000000000:ℚ) (4061603453017,4067113890154), powerIntervalFromScaled (119965539298119081/200000000000000000:ℚ) (4713266982198,4718604866723)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6561457404145,6574450612171), powerIntervalFromScaled (431016251/513949440:ℚ) (6874023586740,6886131081799)⟩,⟨powerIntervalFromScaled (298103867498183611/1000000000000000000:ℚ) (1684332404675,1688852965277), powerIntervalFromScaled (355563300747107863/1000000000000000000:ℚ) (2183158624728,2188163687776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3484788682879,3502078317290)⟩,⟨powerIntervalFromScaled (636509143949083611/1000000000000000000:ℚ) (5143510955316,5148659279312), powerIntervalFromScaled (684927408672407863/1000000000000000000:ℚ) (5729521955469,5734325753422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593)⟩,⟨powerIntervalFromScaled (538643478518783611/1000000000000000000:ℚ) (4023062562765,4028578508198), powerIntervalFromScaled (594923785108807863/1000000000000000000:ℚ) (4656666849507,4662025385599)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6874023586740,6886131081799), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7033203082633,7044833747951)⟩,⟨powerIntervalFromScaled (305980538405133143/1000000000000000000:ℚ) (1750235717869,1754831803639), powerIntervalFromScaled (20952996185494113/62500000000000000:ℚ) (2002083605402,2006935002539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3484788682879,3502078317290), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3596053133407,3613361588267)⟩,⟨powerIntervalFromScaled (649127754373533143/1000000000000000000:ℚ) (5294277213573,5299346060329), powerIntervalFromScaled (42135714334625363/62500000000000000:ℚ) (5597597124756,5602486692406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241)⟩,⟨powerIntervalFromScaled (547203823776133143/1000000000000000000:ℚ) (4117509018991,4123010489487), powerIntervalFromScaled (36016896814200363/62500000000000000:ℚ) (4443386994447,4448813945722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7033203082633,7044833747951), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7194317124910,7205447994662)⟩,⟨powerIntervalFromScaled (60185686172632937/200000000000000000:ℚ) (1707871950038,1712419925183), powerIntervalFromScaled (257576539061757/781250000000000:ℚ) (1953496459208,1958302514904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3596053133407,3613361588267), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061)⟩,⟨powerIntervalFromScaled (129764935184652937/200000000000000000:ℚ) (5290639718113,5295710559158), powerIntervalFromScaled (2104415515380153/3125000000000000:ℚ) (5588331600996,5593227018084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157)⟩,⟨powerIntervalFromScaled (108551776522732937/200000000000000000:ℚ) (4068380217666,4073889629233), powerIntervalFromScaled (3571478570029681/6250000000000000:ℚ) (4388643566732,4394085623530)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7194317124910,7205447994662), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7357368389672,7367976262729)⟩,⟨powerIntervalFromScaled (295113048026291117/1000000000000000000:ℚ) (1659521737585,1664012866639), powerIntervalFromScaled (161692448201477073/500000000000000000:ℚ) (1898696086722,1903448816048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3824156372506,3841453399438)⟩,⟨powerIntervalFromScaled (647765334355391117/1000000000000000000:ℚ) (5277931979848,5283009758485), powerIntervalFromScaled (335949578177377073/500000000000000000:ℚ) (5569853387525,5574760401122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4927968085809,4944367696972)⟩,⟨powerIntervalFromScaled (537473904601991117/1000000000000000000:ℚ) (4010213269526,4015730928177), powerIntervalFromScaled (282881398353177073/500000000000000000:ℚ) (4324665207593,4330123615356)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7357368389672,7367976262729), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7522359528512,7532420970332)⟩,⟨powerIntervalFromScaled (144268743836072933/500000000000000000:ℚ) (1605390408606,1609815373221), powerIntervalFromScaled (316312237874097991/1000000000000000000:ℚ) (1837899047380,1842589823910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3824156372506,3841453399438), powerIntervalFromScaled (331943657/513949440:ℚ) (3941002144567,3958268328576)⟩,⟨powerIntervalFromScaled (322976375923872933/500000000000000000:ℚ) (5256211183038,5261300713203), powerIntervalFromScaled (669633439590697991/1000000000000000000:ℚ) (5542233730720,5547157905814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4927968085809,4944367696972), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492)⟩,⟨powerIntervalFromScaled (265675869178072933/500000000000000000:ℚ) (3943168748506,3948694336925), powerIntervalFromScaled (559252268260397991/1000000000000000000:ℚ) (4251623590378,4257098923382)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7522359528512,7532420970332), powerIntervalFromScaled (267237269/302323200:ℚ) (7689293168980,7698784513480)⟩,⟨powerIntervalFromScaled (28120500023145097/100000000000000000:ℚ) (1545710815646,1550059642676), powerIntervalFromScaled (7712092357155297/25000000000000000:ℚ) (1771348491804,1775967975277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3941002144567,3958268328576), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4059715268693,4076933466151)⟩,⟨powerIntervalFromScaled (64339010496435097/100000000000000000:ℚ) (5225551142630,5230657030797), powerIntervalFromScaled (16665485817017797/25000000000000000:ℚ) (5505560510743,5510507152713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5250976175172,5266880621587)⟩,⟨powerIntervalFromScaled (52439538942075097/100000000000000000:ℚ) (3867430162679,3872962644346), powerIntervalFromScaled (13797710338832797/25000000000000000:ℚ) (4169713085771,4175205151878)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7689293168980,7698784513480), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7858171915058,7867069266439)⟩,⟨powerIntervalFromScaled (273119004014929061/1000000000000000000:ℚ) (1480744690926,1485006683633), powerIntervalFromScaled (299903164610934071/1000000000000000000:ℚ) (1699315410579,1703853477537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4059715268693,4076933466151), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (640080739822429061/1000000000000000000:ℚ) (5186042373873,5191168941918), powerIntervalFromScaled (662860954639634071/1000000000000000000:ℚ) (5459938348931,5464912427055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5250976175172,5266880621587), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003)⟩,⟨powerIntervalFromScaled (516608035358529061/1000000000000000000:ℚ) (3783204485043,3788742009408), powerIntervalFromScaled (543734863991734071/1000000000000000000:ℚ) (4079151290083,4084659036659)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7858171915058,7867069266439), powerIntervalFromScaled (7726969997/8565824000:ℚ) (8028998347603,8037277582154)⟩,⟨powerIntervalFromScaled (66070775738327167/250000000000000000:ℚ) (1410784314240,1414947987322), powerIntervalFromScaled (290574769132263523/1000000000000000000:ℚ) (1622100156665,1626545834691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4302757074764,4319826713943)⟩,⟨powerIntervalFromScaled (159007047443602167/250000000000000000:ℚ) (5137792219411,5142943428446), powerIntervalFromScaled (658362047596163523/1000000000000000000:ℚ) (5405488776568,5410494848636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5584883494803,5600178178087)⟩,⟨powerIntervalFromScaled (126998260840002167/250000000000000000:ℚ) (3690722799026,3696262607837), powerIntervalFromScaled (534735476769663523/1000000000000000000:ℚ) (3980179664425,3985701085557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (8028998347603,8037277582154), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8201775024785,8209411792647)⟩,⟨powerIntervalFromScaled (25470110744200471/100000000000000000:ℚ) (1336154559614,1340207578949), powerIntervalFromScaled (140251437892734799/500000000000000000:ℚ) (1540034296592,1544375702926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4302757074764,4319826713943), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098)⟩,⟨powerIntervalFromScaled (63123619619690471/100000000000000000:ℚ) (5080925038445,5086104413679), powerIntervalFromScaled (326563501534684799/500000000000000000:ℚ) (5342350471837,5347392609901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5584883494803,5600178178087), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5755937247287,5770882957452)⟩,⟨powerIntervalFromScaled (49855399096150471/100000000000000000:ℚ) (3590241072207,3595779407154), powerIntervalFromScaled (262457180532734799/500000000000000000:ℚ) (3873064298565,3878596343749)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (13/64:ℚ) (335379100676,340767652159)⟩ ![
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8201775024785,8209411792647), powerIntervalFromScaled (23646652117/25697472000:ℚ) (8376504482512,8383474209415)⟩,⟨powerIntervalFromScaled (244377059067082431/1000000000000000000:ℚ) (1257215409200,1261144537535), powerIntervalFromScaled (67423032929342039/250000000000000000:ℚ) (1453482863184,1457707148766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098), powerIntervalFromScaled (3552307633/5139494400:ℚ) (4553308394952,4570157468436)⟩,⟨powerIntervalFromScaled (625708733164982431/1000000000000000000:ℚ) (5015582464524,5020793021206), powerIntervalFromScaled (161790098367367039/250000000000000000:ℚ) (5270679574413,5275761291772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5755937247287,5770882957452), powerIntervalFromScaled (80425553021/102789888000:ℚ) (5929731136943,5944297893567)⟩,⟨powerIntervalFromScaled (488294690651882431/1000000000000000000:ℚ) (3482041075454,3487573087317), powerIntervalFromScaled (128568977366792039/250000000000000000:ℚ) (3758096817079,3763635301579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (335379100676,340767652159), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (23646652117/25697472000:ℚ) (8376504482512,8383474209415), powerIntervalFromScaled (397992053/428291200:ℚ) (8553189234845,8559467123811)⟩,⟨powerIntervalFromScaled (233315260252581729/1000000000000000000:ℚ) (1174365054321,1178156104536), powerIntervalFromScaled (258147501568591743/1000000000000000000:ℚ) (1362847107058,1366940407391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/5139494400:ℚ) (4553308394952,4570157468436), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848)⟩,⟨powerIntervalFromScaled (619450037048881729/1000000000000000000:ℚ) (4941923741051,4947167911583), powerIntervalFromScaled (640467110324591743/1000000000000000000:ℚ) (5190650091053,5195774270556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80425553021/102789888000:ℚ) (5929731136943,5944297893567), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6106270143269,6120427532285)⟩,⟨powerIntervalFromScaled (477219219405181729/1000000000000000000:ℚ) (3366431469156,3371951128720), powerIntervalFromScaled (502824836125491743/1000000000000000000:ℚ) (3635595450386,3641134967575)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8553189234845,8559467123811), powerIntervalFromScaled (12172632653/12848736000:ℚ) (8912434572709,8917253512400)⟩,⟨powerIntervalFromScaled (40706847949366319/200000000000000000:ℚ) (960556870679,963949175671), powerIntervalFromScaled (125371288661429961/500000000000000000:ℚ) (1305705119862,1309711206537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4943272401760,4959650741956)⟩,⟨powerIntervalFromScaled (119858903358246319/200000000000000000:ℚ) (4707102497290,4712442680870), powerIntervalFromScaled (318960337037829961/500000000000000000:ℚ) (5160306376704,5165446172349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6106270143269,6120427532285), powerIntervalFromScaled (492774913/604646400:ℚ) (6467603126812,6480848826612)⟩,⟨powerIntervalFromScaled (89434941665126319/200000000000000000:ℚ) (3059200928321,3064658139649), powerIntervalFromScaled (247717243240229961/500000000000000000:ℚ) (3557228932377,3562765865249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (12172632653/12848736000:ℚ) (8912434572709,8917253512400), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9279530728810,9282788900216)⟩,⟨powerIntervalFromScaled (88688685902260393/500000000000000000:ℚ) (784521628543,787532109466), powerIntervalFromScaled (223000079859274469/1000000000000000000:ℚ) (1098757178464,1102414541999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4943272401760,4959650741956), powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787)⟩,⟨powerIntervalFromScaled (291394230123710393/500000000000000000:ℚ) (4517549275395,4522954146867), powerIntervalFromScaled (619916296954174469/1000000000000000000:ℚ) (4947399113179,4952640841558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (492774913/604646400:ℚ) (6467603126812,6480848826612), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298)⟩,⟨powerIntervalFromScaled (210219024448160393/500000000000000000:ℚ) (2793849200126,2799215214268), powerIntervalFromScaled (467483224448974469/1000000000000000000:ℚ) (3265842908695,3271346966293)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9279530728810,9282788900216), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (31280378334798363/1000000000000000000:ℚ) (61023152151,61493176197), powerIntervalFromScaled (99868463559612769/500000000000000000:ℚ) (934299022292,937637700027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (303209503524212769/500000000000000000:ℚ) (4789687145489,4794995526877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (221846256684712769/500000000000000000:ℚ) (3024206158927,3029653394263)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3026903284833/10000000000000:ℚ) (1722608307917,1727173196064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407)⟩,⟨powerIntervalFromScaled (2227486723593/10000000000000:ℚ) (1096934633905,1100588680184), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15223322394774,15253529223603)⟩,⟨powerIntervalFromScaled (204509308340591117/1000000000000000000:ℚ) (967336867890,970742842878), powerIntervalFromScaled (338805403869234071/1000000000000000000:ℚ) (2033427934788,2038307637235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9792945221665,9793907223115)⟩,⟨powerIntervalFromScaled (207156796179565929/1000000000000000000:ℚ) (985822671529,989265555499), powerIntervalFromScaled (318954266581908883/1000000000000000000:ℚ) (1860535864856,1865250057254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13214638448115,13232024637579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (136654945266834071/1000000000000000000:ℚ) (534443085016,536803895675)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15223322394774,15253529223603), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16198807021714,16235705280060)⟩,⟨powerIntervalFromScaled (253669215155483611/1000000000000000000:ℚ) (1328195468184,1332236321855), powerIntervalFromScaled (2507555039177181/6250000000000000:ℚ) (2607840644985,2613120300479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9792945221665,9793907223115), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308)⟩,⟨powerIntervalFromScaled (1032058304417819/6250000000000000:ℚ) (706111644617,708933562258), powerIntervalFromScaled (289368502155416389/1000000000000000000:ℚ) (1612199677685,1616633114553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13214638448115,13232024637579), powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487)⟩,⟨powerIntervalFromScaled (52800820489583611/1000000000000000000:ℚ) (131859882971,132721553320), powerIntervalFromScaled (10274022617727/48828125000000:ℚ) (1008704800298,1012192648163)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16198807021714,16235705280060), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16698565327745,16739000924285)⟩,⟨powerIntervalFromScaled (65029278804711407/200000000000000000:ℚ) (1913936388151,1918704184094), powerIntervalFromScaled (81322602779639081/200000000000000000:ℚ) (2659701014274,2665006696345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308), powerIntervalFromScaled (13421754811/12848736000:ℚ) (10969116710787,10973903738958)⟩,⟨powerIntervalFromScaled (33979340926900919/200000000000000000:ℚ) (736316700907,739212736828), powerIntervalFromScaled (47555624431908593/200000000000000000:ℚ) (1207572882438,1211420301087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14865137809062,14892961176724)⟩,⟨powerIntervalFromScaled (27124491351631407/200000000000000000:ℚ) (528511039750,530854562454), powerIntervalFromScaled (44401807828419081/200000000000000000:ℚ) (1091578390283,1095222661084)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16698565327745,16739000924285), powerIntervalFromScaled (331943657/256974720:ℚ) (17206352751579,17250455293826)⟩,⟨powerIntervalFromScaled (34670414003009091/100000000000000000:ℚ) (2103577752156,2108518182683), powerIntervalFromScaled (431809177066563913/1000000000000000000:ℚ) (2905759927476,2911168831754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13421754811/12848736000:ℚ) (10969116710787,10973903738958), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104)⟩,⟨powerIntervalFromScaled (154892881705636087/1000000000000000000:ℚ) (642644547965,645304270713), powerIntervalFromScaled (22624072166570909/100000000000000000:ℚ) (1122336355062,1126036227427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14865137809062,14892961176724), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436)⟩,⟨powerIntervalFromScaled (16336138816179091/100000000000000000:ℚ) (695013881657,697808081893), powerIntervalFromScaled (253743707227563913/1000000000000000000:ℚ) (1328769522641,1332811256168)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17206352751579,17250455293826), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17722182919452,17770083389778)⟩,⟨powerIntervalFromScaled (22918563559760897/62500000000000000:ℚ) (2284504347333,2289585414546), powerIntervalFromScaled (455465131394518553/1000000000000000000:ℚ) (3143033906873,3148512578733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11791763739192,11800934632715)⟩,⟨powerIntervalFromScaled (141449744311781447/1000000000000000000:ℚ) (562267280108,564707871300), powerIntervalFromScaled (13517941532751603/62500000000000000:ℚ) (1050426597289,1053994427189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16022613784158,16058282277648)⟩,⟨powerIntervalFromScaled (11867265215029647/62500000000000000:ℚ) (867214616183,870411155140), powerIntervalFromScaled (284285020181518553/1000000000000000000:ℚ) (1570691006966,1575072117942)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17722182919452,17770083389778), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17983118244757,18032967223102)⟩,⟨powerIntervalFromScaled (200996490929667413/500000000000000000:ℚ) (2615345507311,2620629024551), powerIntervalFromScaled (28191639804158849/62500000000000000:ℚ) (3098461699669,3103929386226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11791763739192,11800934632715), powerIntervalFromScaled (9335954979/8565824000:ℚ) (12002340853268,12012678446700)⟩,⟨powerIntervalFromScaled (9435165048353651/62500000000000000:ℚ) (618790687754,621387052591), powerIntervalFromScaled (95524468083332587/500000000000000000:ℚ) (875108493653,878322153163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16022613784158,16058282277648), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16319153809633,16356897283347)⟩,⟨powerIntervalFromScaled (116018034164967413/500000000000000000:ℚ) (1164901551214,1168676280224), powerIntervalFromScaled (17716202680690099/62500000000000000:ℚ) (1563981035592,1568353533921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17983118244757,18032967223102), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (102800055385551071/250000000000000000:ℚ) (2703977220759,2709303917329), powerIntervalFromScaled (57664558071673469/125000000000000000:ℚ) (3202638322577,3208130200142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9335954979/8565824000:ℚ) (12002340853268,12012678446700), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (18228929099151531/125000000000000000:ℚ) (588086627960,590599389658), powerIntervalFromScaled (46719379401673929/250000000000000000:ℚ) (847133574454,850286070093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16319153809633,16356897283347), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (61200944507451071/250000000000000000:ℚ) (1260447538304,1264381882873), powerIntervalFromScaled (37171217475860969/125000000000000000:ℚ) (1678231445697,1682744820426)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18511037713258,18564883638845)⟩,⟨powerIntervalFromScaled (21000375229237121/50000000000000000:ℚ) (2789639679749,2795003950551), powerIntervalFromScaled (117792179214342783/250000000000000000:ℚ) (3303804915135,3309315401073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (28473607063/25697472000:ℚ) (12429407371906,12442164617991)⟩,⟨powerIntervalFromScaled (35275796307007217/250000000000000000:ℚ) (560241065091,562675917919), powerIntervalFromScaled (9155530832632879/50000000000000000:ℚ) (822123166156,825219801104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (131733679919/102789888000:ℚ) (16920860055123,16962892036129)⟩,⟨powerIntervalFromScaled (12862870011027121/50000000000000000:ℚ) (1355937014435,1360019963143), powerIntervalFromScaled (77742389146442783/250000000000000000:ℚ) (1792395532880,1797037963885)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820), powerIntervalFromScaled (67/128:ℚ) (2518732780460,2535090373222)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18511037713258,18564883638845), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18644278956259,18699145059738)⟩,⟨powerIntervalFromScaled (218767082513964141/500000000000000000:ℚ) (2962633945837,2968062144633), powerIntervalFromScaled (93428640115307511/200000000000000000:ℚ) (3262347621345,3267851053793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28473607063/25697472000:ℚ) (12429407371906,12442164617991), powerIntervalFromScaled (57180085189/51394944000:ℚ) (12537407152961,12550787422812)⟩,⟨powerIntervalFromScaled (29538512623212489/200000000000000000:ℚ) (599165307692,601708507685), powerIntervalFromScaled (85314434553635859/500000000000000000:ℚ) (740991338338,743898676071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (16920860055123,16962892036129), powerIntervalFromScaled (264582753901/205579776000:ℚ) (17073085892384,17116219081028)⟩,⟨powerIntervalFromScaled (139258199607214141/500000000000000000:ℚ) (1524010391592,1528330680000), powerIntervalFromScaled (61770120541107511/200000000000000000:ℚ) (1774449979009,1779072867585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2518732780460,2535090373222), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18644278956259,18699145059738), powerIntervalFromScaled (1017399767/755808000:ℚ) (18778025160447,18833919859888)⟩,⟨powerIntervalFromScaled (441736895362701103/1000000000000000000:ℚ) (3004609591506,3010050974650), powerIntervalFromScaled (23583350453455313/50000000000000000:ℚ) (3308948300563,3314459606795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57180085189/51394944000:ℚ) (12537407152961,12550787422812), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336)⟩,⟨powerIntervalFromScaled (7286692519304687/50000000000000000:ℚ) (587507583556,590018745740), powerIntervalFromScaled (168950284967098897/1000000000000000000:ℚ) (730288181436,733169576148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264582753901/205579776000:ℚ) (17073085892384,17116219081028), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808)⟩,⟨powerIntervalFromScaled (284617588975201103/1000000000000000000:ℚ) (1573395941713,1577780512409), powerIntervalFromScaled (15765142528055313/50000000000000000:ℚ) (1829274127553,1833955872121)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (69/128:ℚ) (2681583519825,2698204962557)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18778025160447,18833919859888), powerIntervalFromScaled (23138685073/17131648000:ℚ) (18912276530172,18969208264368)⟩,⟨powerIntervalFromScaled (445838640622109667/1000000000000000000:ℚ) (3045758687678,3051212138664), powerIntervalFromScaled (119022471300303889/250000000000000000:ℚ) (3354713549842,3360231627283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336), powerIntervalFromScaled (11529165463/10278988800:ℚ) (12754888191942,12769536410363)⟩,⟨powerIntervalFromScaled (35969325049821111/250000000000000000:ℚ) (576525906017,579006569142), powerIntervalFromScaled (167373807487590333/1000000000000000000:ℚ) (720281652433,723138578697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17379699258729,17425070017981)⟩,⟨powerIntervalFromScaled (290639341809809667/1000000000000000000:ℚ) (1622630686795,1627077018204), powerIntervalFromScaled (80419015140628889/250000000000000000:ℚ) (1883948780246,1888686754928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2681583519825,2698204962557), powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (18912276530172,18969208264368), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19047033269180,19105010497594)⟩,⟨powerIntervalFromScaled (449839155626742909/1000000000000000000:ℚ) (3086064631398,3091529091615), powerIntervalFromScaled (19216462312490183/40000000000000000:ℚ) (3399625756697,3405149565537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11529165463/10278988800:ℚ) (12754888191942,12769536410363), powerIntervalFromScaled (28939349189/25697472000:ℚ) (12864369930747,12879663121760)⟩,⟨powerIntervalFromScaled (5684927190845817/40000000000000000:ℚ) (566211329375,568663058790), powerIntervalFromScaled (165899678196257091/1000000000000000000:ℚ) (710964896992,713798853017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17379699258729,17425070017981), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17534087514042,17580594709598)⟩,⟨powerIntervalFromScaled (296581428482442909/1000000000000000000:ℚ) (1671688100426,1676193731089), powerIntervalFromScaled (13118799160506183/40000000000000000:ℚ) (1938447069329,1943238713846)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939), powerIntervalFromScaled (71/128:ℚ) (2849856861382,2866702093786)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19047033269180,19105010497594), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19182295580616,19241326783327)⟩,⟨powerIntervalFromScaled (226869099251923283/500000000000000000:ℚ) (3125511275364,3130985742824), powerIntervalFromScaled (19385270376368697/40000000000000000:ℚ) (3443667759780,3449196321732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28939349189/25697472000:ℚ) (12864369930747,12879663121760), powerIntervalFromScaled (19370523147/17131648000:ℚ) (12974346134923,12990291662469)⟩,⟨powerIntervalFromScaled (5618870107063303/40000000000000000:ℚ) (556555323740,558979709945), powerIntervalFromScaled (82264067669726717/500000000000000000:ℚ) (702331497012,705144003238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17534087514042,17580594709598), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17689197299374,17736852747264)⟩,⟨powerIntervalFromScaled (151221811495023283/500000000000000000:ℚ) (1720542442419,1725104971043), powerIntervalFromScaled (13367374232116697/40000000000000000:ℚ) (1992742871044,1997585690663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2849856861382,2866702093786), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19182295580616,19241326783327), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19318063667029,19378157344680)⟩,⟨powerIntervalFromScaled (14297985331137283/31250000000000000:ℚ) (3164082920041,3169566448100), powerIntervalFromScaled (244375113033406621/500000000000000000:ℚ) (3486822841205,3492355238231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19370523147/17131648000:ℚ) (12974346134923,12990291662469), powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510)⟩,⟨powerIntervalFromScaled (69461639475093379/500000000000000000:ℚ) (547549796697,549948453919), powerIntervalFromScaled (2550928343326671/15625000000000000:ℚ) (694375487201,697168084914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17689197299374,17736852747264), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144)⟩,⟨powerIntervalFromScaled (9632053202256033/31250000000000000:ℚ) (1769168721288,1773785806710), powerIntervalFromScaled (170159472156606621/500000000000000000:ℚ) (2046810772004,2051702337409)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (73/128:ℚ) (3023572987444,3040600256490)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19318063667029,19378157344680), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19454337730373,19515502404116)⟩,⟨powerIntervalFromScaled (46123091637877919/100000000000000000:ℚ) (3201764306287,3207256002346), powerIntervalFromScaled (492766697330397619/1000000000000000000:ℚ) (3529074719290,3534610092321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510), powerIntervalFromScaled (58577311567/51394944000:ℚ) (13195782891798,13213055278996)⟩,⟨powerIntervalFromScaled (137478015181602381/1000000000000000000:ℚ) (539187114745,541561679524), powerIntervalFromScaled (16209374604592081/100000000000000000:ℚ) (687091371172,689865621118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18001582897957,18051570443977)⟩,⟨powerIntervalFromScaled (31392744712777919/100000000000000000:ℚ) (1817542659826,1822212020893), powerIntervalFromScaled (346373501316497619/1000000000000000000:ℚ) (2100626038205,2105563985300)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (3023572987444,3040600256490), powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19454337730373,19515502404116), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19591117972014,19653362183460)⟩,⟨powerIntervalFromScaled (116206030843256509/250000000000000000:ℚ) (3238540608383,3244039632581), powerIntervalFromScaled (124170229031231891/250000000000000000:ℚ) (3570407541761,3575945089396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58577311567/51394944000:ℚ) (13195782891798,13213055278996), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13307243918613,13325190876130)⟩,⟨powerIntervalFromScaled (34034053652018109/250000000000000000:ℚ) (531460124414,533812254222), powerIntervalFromScaled (40257840121118491/250000000000000000:ℚ) (680474137006,683231618023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18001582897957,18051570443977), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18158859426869,18210030891088)⟩,⟨powerIntervalFromScaled (79887160032856509/250000000000000000:ℚ) (1865640663408,1870360078780), powerIntervalFromScaled (88086946721931891/250000000000000000:ℚ) (2154164586415,2159146616060)⟩⟩])

private theorem secondRRLLRLLChecked : secondRRLLRLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156), powerIntervalFromScaled (149/256:ℚ) (3157443773867,3174579171982)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19591117972014,19653362183460), powerIntervalFromScaled (141393692131/102789888000:ℚ) (19659697972462,19722485162243)⟩,⟨powerIntervalFromScaled (236713839278080921/500000000000000000:ℚ) (3327142501344,3332656612850), powerIntervalFromScaled (49356745450027399/100000000000000000:ℚ) (3537517887501,3543053763673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13307243918613,13325190876130), powerIntervalFromScaled (117853236323/102789888000:ℚ) (13363160197419,13381447235509)⟩,⟨powerIntervalFromScaled (14053633817312601/100000000000000000:ℚ) (556931958296,559357415739), powerIntervalFromScaled (77479863391969079/500000000000000000:ℚ) (643052746776,645713541966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18158859426869,18210030891088), powerIntervalFromScaled (545896418747/411159552000:ℚ) (18237768779645,18289536686027)⟩,⟨powerIntervalFromScaled (165100912020830921/500000000000000000:ℚ) (1957891635494,1962701866969), powerIntervalFromScaled (35027260687867399/100000000000000000:ℚ) (2135518936004,2140485843195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (149/256:ℚ) (3157443773867,3174579171982), powerIntervalFromScaled (75/128:ℚ) (3202751591520,3219917487352)⟩ ![
    ⟨⟨powerIntervalFromScaled (141393692131/102789888000:ℚ) (19659697972462,19722485162243), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19728404592732,19791736903898)⟩,⟨powerIntervalFromScaled (59396615264375289/125000000000000000:ℚ) (3345208822063,3350725570963), powerIntervalFromScaled (495421913454592277/1000000000000000000:ℚ) (3557096076269,3562633002570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117853236323/102789888000:ℚ) (13363160197419,13381447235509), powerIntervalFromScaled (59043053693/51394944000:ℚ) (13419200359041,13437829345221)⟩,⟨powerIntervalFromScaled (139968842413107723/1000000000000000000:ℚ) (553625365180,556041404739), powerIntervalFromScaled (19310106923662211/125000000000000000:ℚ) (640130286858,642783395371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (545896418747/411159552000:ℚ) (18237768779645,18289536686027), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18316858917148,18369226260396)⟩,⟨powerIntervalFromScaled (41622500354162789/125000000000000000:ℚ) (1982182768337,1987015811265), powerIntervalFromScaled (353170849104392277/1000000000000000000:ℚ) (2161574238793,2166562210394)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3202751591520,3219917487352), powerIntervalFromScaled (151/256:ℚ) (3248402018042,3265595596903)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19728404592732,19791736903898), powerIntervalFromScaled (141859434257/102789888000:ℚ) (19797237857829,19861117435974)⟩,⟨powerIntervalFromScaled (476892509406045593/1000000000000000000:ℚ) (3363040195206,3368559403209), powerIntervalFromScaled (3107816558583007/6250000000000000:ℚ) (3576436580425,3581974384886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59043053693/51394944000:ℚ) (13419200359041,13437829345221), powerIntervalFromScaled (39439659483/34263296000:ℚ) (13475364432827,13494337237539)⟩,⟨powerIntervalFromScaled (217855266359717/1562500000000000:ℚ) (550476293080,552883335703), powerIntervalFromScaled (154027913963054407/1000000000000000000:ℚ) (637370001980,640015831887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18316858917148,18369226260396), powerIntervalFromScaled (548127206873/411159552000:ℚ) (18396129883666,18449099662967)⟩,⟨powerIntervalFromScaled (335737941847645593/1000000000000000000:ℚ) (2006391678900,2011247009970), powerIntervalFromScaled (17385198831669/48828125000000:ℚ) (2187547769964,2192556269103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (151/256:ℚ) (3248402018042,3265595596903), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (141859434257/102789888000:ℚ) (19797237857829,19861117435974), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19866197792724,19930626785982)⟩,⟨powerIntervalFromScaled (747791269319247/1562500000000000:ℚ) (3380634911044,3386156406044), powerIntervalFromScaled (249526815712810851/500000000000000000:ℚ) (3595537589211,3601076106477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39439659483/34263296000:ℚ) (13475364432827,13494337237539), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682)⟩,⟨powerIntervalFromScaled (69455976352189149/500000000000000000:ℚ) (547484099785,549882568492), powerIntervalFromScaled (480002906674631/3125000000000000:ℚ) (634771409543,637410370730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548127206873/411159552000:ℚ) (18396129883666,18449099662967), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426)⟩,⟨powerIntervalFromScaled (2115472593425113/6250000000000000:ℚ) (2030515652148,2035392755514), powerIntervalFromScaled (179453323535010851/500000000000000000:ℚ) (2213436746765,2218465244446)⟩⟩]))

private theorem secondRRLLRLRChecked : secondRRLLRLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split secondRRLLRLL secondRRLLRLR

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLRLLChecked secondRRLLRLRChecked

private def secondRRLLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (153/256:ℚ) (3340731880285,3357972281149)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19866197792724,19930626785982), powerIntervalFromScaled (2790689733/2015488000:ℚ) (19935284422352,20000264981390)⟩,⟨powerIntervalFromScaled (480254603099508419/1000000000000000000:ℚ) (3397991285431,3403514901420), powerIntervalFromScaled (500830828970445117/1000000000000000000:ℚ) (3614397317404,3619936388652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682), powerIntervalFromScaled (4751388823/4111595520:ℚ) (13588064434035,13607730498815)⟩,⟨powerIntervalFromScaled (138422619287054883/1000000000000000000:ℚ) (544648177571,547038497369), powerIntervalFromScaled (153199931365191581/1000000000000000000:ℚ) (632334060781,634966564870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426), powerIntervalFromScaled (550357994999/411159552000:ℚ) (18555214480494,18609398147374)⟩,⟨powerIntervalFromScaled (341192996167608419/1000000000000000000:ℚ) (2054552009128,2059450376385), powerIntervalFromScaled (361744145568845117/1000000000000000000:ℚ) (2239238421847,2244286396924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (153/256:ℚ) (3340731880285,3357972281149), powerIntervalFromScaled (77/128:ℚ) (3387411903068,3404671393224)⟩ ![
    ⟨⟨powerIntervalFromScaled (2790689733/2015488000:ℚ) (19935284422352,20000264981390), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20004497771611,20070032049632)⟩,⟨powerIntervalFromScaled (60237131736590343/125000000000000000:ℚ) (3415107659631,3420633236613), powerIntervalFromScaled (100516442311068167/200000000000000000:ℚ) (3633014005176,3638553478028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4751388823/4111595520:ℚ) (13588064434035,13607730498815), powerIntervalFromScaled (19836265273/17131648000:ℚ) (13644600419901,13664615932045)⟩,⟨powerIntervalFromScaled (27591880040671833/200000000000000000:ℚ) (541967953740,544350551542), powerIntervalFromScaled (19103118117372157/125000000000000000:ℚ) (630057541187,632684001449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550357994999/411159552000:ℚ) (18555214480494,18609398147374), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18635028198980,18689823326323)⟩,⟨powerIntervalFromScaled (42986257463365343/125000000000000000:ℚ) (2078498106288,2083417236441), powerIntervalFromScaled (72912267844888167/200000000000000000:ℚ) (2264950082614,2270017021763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3387411903068,3404671393224), powerIntervalFromScaled (155/256:ℚ) (3434435708885,3451711374279)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20004497771611,20070032049632), powerIntervalFromScaled (142790918509/102789888000:ℚ) (20073837865364,20139928018099)⟩,⟨powerIntervalFromScaled (483513737195031449/1000000000000000000:ℚ) (3431982400164,3437509784071), powerIntervalFromScaled (126076937228206177/250000000000000000:ℚ) (3651385917917,3656925646354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19836265273/17131648000:ℚ) (13644600419901,13664615932045), powerIntervalFromScaled (119250462701/102789888000:ℚ) (13701260434818,13721627276426)⟩,⟨powerIntervalFromScaled (34380581313618823/250000000000000000:ℚ) (539442891138,541818195682), powerIntervalFromScaled (152475997975968551/1000000000000000000:ℚ) (627941470895,630562302173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18635028198980,18689823326323), powerIntervalFromScaled (4420710265/3289276416:ℚ) (18715022922837,18770432527702)⟩,⟨powerIntervalFromScaled (346566779931931449/1000000000000000000:ℚ) (2102351334818,2107290734254), powerIntervalFromScaled (91839549968281177/250000000000000000:ℚ) (2290569050601,2295654448288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (155/256:ℚ) (3434435708885,3451711374279), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (142790918509/102789888000:ℚ) (20073837865364,20139928018099), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20143304728437,20209952914145)⟩,⟨powerIntervalFromScaled (242552312812368597/500000000000000000:ℚ) (3448613898648,3454142941252), powerIntervalFromScaled (101201482191849487/200000000000000000:ℚ) (3669511346097,3675051190375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119250462701/102789888000:ℚ) (13701260434818,13721627276426), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13758044507885,13778764563959)⟩,⟨powerIntervalFromScaled (27422284811870513/200000000000000000:ℚ) (537072488660,539440930427), powerIntervalFromScaled (76076558714931403/500000000000000000:ℚ) (625985505087,628601123707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4420710265/3289276416:ℚ) (18715022922837,18770432527702), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855)⟩,⟨powerIntervalFromScaled (174611565686018597/500000000000000000:ℚ) (2126109120023,2131068302481), powerIntervalFromScaled (74026939906049487/200000000000000000:ℚ) (2316092680866,2321196039316)⟩⟩]))

private theorem secondRRLLRRLChecked : secondRRLLRRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (157/256:ℚ) (3529515825575,3546815001267)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20143304728437,20209952914145), powerIntervalFromScaled (28651332127/20557977600:ℚ) (20212898385622,20280106765084)⟩,⟨powerIntervalFromScaled (486669691965821677/1000000000000000000:ℚ) (3465000571654,3470531130483), powerIntervalFromScaled (50768116779133703/100000000000000000:ℚ) (3687388605107,3692928431671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13758044507885,13778764563959), powerIntervalFromScaled (39905401609/34263296000:ℚ) (13814952668146,13836027826588)⟩,⟨powerIntervalFromScaled (13672672605826297/100000000000000000:ℚ) (534856281749,537218292886), powerIntervalFromScaled (151856330089378323/1000000000000000000:ℚ) (624189334343,626800158040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855), powerIntervalFromScaled (554819571251/411159552000:ℚ) (18875555562149,18932203191040)⟩,⟨powerIntervalFromScaled (351859088717621677/1000000000000000000:ℚ) (2149768920707,2154747407245), powerIntervalFromScaled (37289081038693703/100000000000000000:ℚ) (2341518361404,2346639190570)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (157/256:ℚ) (3529515825575,3546815001267), powerIntervalFromScaled (79/128:ℚ) (3577572710390,3594879172434)⟩ ![
    ⟨⟨powerIntervalFromScaled (28651332127/20557977600:ℚ) (20212898385622,20280106765084), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20282618861674,20350389598192)⟩,⟨powerIntervalFromScaled (244104454582995127/500000000000000000:ℚ) (3481140860567,3486672798815), powerIntervalFromScaled (20373159587397313/40000000000000000:ℚ) (3705016035128,3710555716522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39905401609/34263296000:ℚ) (13814952668146,13836027826588), powerIntervalFromScaled (11994907589/10278988800:ℚ) (13871984944599,13893417096205)⟩,⟨powerIntervalFromScaled (5454730420550687/40000000000000000:ℚ) (532793842866,535149857104), powerIntervalFromScaled (75792831290804873/500000000000000000:ℚ) (622552685009,625159132839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (554819571251/411159552000:ℚ) (18875555562149,18932203191040), powerIntervalFromScaled (277967482657/205579776000:ℚ) (18956093565157,19013364749431)⟩,⟨powerIntervalFromScaled (177237313409345127/500000000000000000:ℚ) (2173328228594,2178325547554), powerIntervalFromScaled (15025060192353313/40000000000000000:ℚ) (2366843512587,2371981330113)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3577572710390,3594879172434), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20282618861674,20350389598192), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20422440369227,20491342319830)⟩,⟨powerIntervalFromScaled (484224956774850969/1000000000000000000:ℚ) (3439414461277,3444942601356), powerIntervalFromScaled (51800493500503009/100000000000000000:ℚ) (3798269145343,3803805973167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11994907589/10278988800:ℚ) (13871984944599,13893417096205), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694)⟩,⟨powerIntervalFromScaled (13027191860856991/100000000000000000:ℚ) (498112690226,500366020117), powerIntervalFromScaled (156838434932649031/1000000000000000000:ℚ) (654559246330,657250112103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (18956093565157,19013364749431), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106)⟩,⟨powerIntervalFromScaled (351572427123150969/1000000000000000000:ℚ) (2147191841404,2152168244406), powerIntervalFromScaled (38649475903263009/100000000000000000:ℚ) (2468311852023,2473513686030)⟩⟩])

private theorem secondRRLLRRRChecked : secondRRLLRRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split secondRRLLRRL secondRRLLRRR

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLLRRLChecked secondRRLLRRRChecked

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (81/128:ℚ) (3773252381826,3790557634521)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20422440369227,20491342319830), powerIntervalFromScaled (962806773/685265920:ℚ) (20562769448438,20632811296496)⟩,⟨powerIntervalFromScaled (487096643035401351/1000000000000000000:ℚ) (3469475186763,3475006139325), powerIntervalFromScaled (521196454509042599/1000000000000000000:ℚ) (3832759527836,3838294422968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694), powerIntervalFromScaled (60440280071/51394944000:ℚ) (14101355790521,14124234880481)⟩,⟨powerIntervalFromScaled (129661187092457401/1000000000000000000:ℚ) (494679759789,496922731204), powerIntervalFromScaled (156505197705598649/1000000000000000000:ℚ) (652513503957,655199045936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19280057817364,19339853615594)⟩,⟨powerIntervalFromScaled (356623921730201351/1000000000000000000:ℚ) (2192749374909,2197761929013), powerIntervalFromScaled (391900686418842599/1000000000000000000:ℚ) (2519288605126,2524520213540)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3773252381826,3790557634521), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20562769448438,20632811296496), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20703606296085,20774796745020)⟩,⟨powerIntervalFromScaled (15308262235179809/31250000000000000:ℚ) (3498527120458,3504060418632), powerIntervalFromScaled (262141888327931903/500000000000000000:ℚ) (3866218799376,3871751373276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60440280071/51394944000:ℚ) (14101355790521,14124234880481), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14216786660910,14240400639765)⟩,⟨powerIntervalFromScaled (64577916934818097/500000000000000000:ℚ) (491844921758,494079312278), powerIntervalFromScaled (38153558170397/244140625000000:ℚ) (651113625634,653795519027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19280057817364,19339853615594), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278)⟩,⟨powerIntervalFromScaled (11299788388073559/31250000000000000:ℚ) (2237863704483,2242910653138), powerIntervalFromScaled (198612265990831903/500000000000000000:ℚ) (2569816593169,2575076181102)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (83/128:ℚ) (3974468885433,3991723218545)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20703606296085,20774796745020), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20844951108390,20917298881622)⟩,⟨powerIntervalFromScaled (98505598795279779/200000000000000000:ℚ) (3526559087154,3532094304400), powerIntervalFromScaled (131816667795226023/250000000000000000:ℚ) (3898634724979,3904164634463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14216786660910,14240400639765), powerIntervalFromScaled (20302007399/17131648000:ℚ) (14332714802402,14357071313898)⟩,⟨powerIntervalFromScaled (32189021397873977/250000000000000000:ℚ) (489606189347,491833785929), powerIntervalFromScaled (31230793908220221/200000000000000000:ℚ) (650359538245,653039464335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19606923737570,19669292989217)⟩,⟨powerIntervalFromScaled (73296030790699779/200000000000000000:ℚ) (2282516293109,2287595935488), powerIntervalFromScaled (100616520485101023/250000000000000000:ℚ) (2619876599094,2625162432176)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3974468885433,3991723218545), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20844951108390,20917298881622), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20986804081021,21060317921919)⟩,⟨powerIntervalFromScaled (247543622247834469/500000000000000000:ℚ) (3553560295390,3559097044065), powerIntervalFromScaled (530144910450506023/1000000000000000000:ℚ) (3929995449778,3935522395587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20302007399/17131648000:ℚ) (14332714802402,14357071313898), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393)⟩,⟨powerIntervalFromScaled (128462166302093977/1000000000000000000:ℚ) (487962226566,490184824338), powerIntervalFromScaled (78068193051565531/500000000000000000:ℚ) (650251764872,652931409689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19606923737570,19669292989217), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159)⟩,⟨powerIntervalFromScaled (185642253706834469/500000000000000000:ℚ) (2326689073588,2331799763941), powerIntervalFromScaled (407625125074506023/1000000000000000000:ℚ) (2669449861575,2674760265295)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (85/128:ℚ) (4181239807274,4198392010103)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20986804081021,21060317921919), powerIntervalFromScaled (4302470131/3023232000:ℚ) (21129165409095,21203854080927)⟩,⟨powerIntervalFromScaled (497541939514794793/1000000000000000000:ℚ) (3579520334107,3585058264016), powerIntervalFromScaled (532918269400910783/1000000000000000000:ℚ) (3960289495643,3965813221005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14566063812507,14591928411924)⟩,⟨powerIntervalFromScaled (128274297499389217/1000000000000000000:ℚ) (486912359037,489131760096), powerIntervalFromScaled (156224424223205207/1000000000000000000:ℚ) (650791430371,653472483365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19936694088320,20001685913549)⟩,⟨powerIntervalFromScaled (376006100134594793/1000000000000000000:ℚ) (2370364434425,2375504581413), powerIntervalFromScaled (412701452663110783/1000000000000000000:ℚ) (2718518061877,2723851420898)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4181239807274,4198392010103), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (21129165409095,21203854080927), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21272035287180,21347907573066)⟩,⟨powerIntervalFromScaled (499891877735767861/1000000000000000000:ℚ) (3604429169556,3609967966501), powerIntervalFromScaled (267793262740059147/500000000000000000:ℚ) (3989505758040,3995026047221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14566063812507,14591928411924), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14683485136112,14710115336338)⟩,⟨powerIntervalFromScaled (64096349096340853/500000000000000000:ℚ) (486456583317,488674595535), powerIntervalFromScaled (156418281923032139/1000000000000000000:ℚ) (651980265794,654664418498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19936694088320,20001685913549), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539)⟩,⟨powerIntervalFromScaled (380644745658267861/1000000000000000000:ℚ) (2413525206631,2418693272627), powerIntervalFromScaled (208847429213709147/500000000000000000:ℚ) (2767063311535,2772418068983)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21272035287180,21347907573066), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21415413909300,21492478612164)⟩,⟨powerIntervalFromScaled (251068430039945983/500000000000000000:ℚ) (3628277142443,3633816526755), powerIntervalFromScaled (107629891718177559/200000000000000000:ℚ) (4017633503112,4023150179956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14683485136112,14710115336338), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14801404640815,14828808176660)⟩,⟨powerIntervalFromScaled (25643516991902441/200000000000000000:ℚ) (486595574705,488814010526), powerIntervalFromScaled (78359077513454017/500000000000000000:ℚ) (653820611634,656509556314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20269371613023,20337035410999)⟩,⟨powerIntervalFromScaled (192600129841145983/500000000000000000:ℚ) (2456154651341,2461349151714), powerIntervalFromScaled (84521027694877559/200000000000000000:ℚ) (2815068140771,2820442797504)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21415413909300,21492478612164), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21559301468940,21637567411458)⟩,⟨powerIntervalFromScaled (12606917240980721/25000000000000000:ℚ) (3651054965304,3656594690369), powerIntervalFromScaled (33787928189780199/62500000000000000:ℚ) (4044662364988,4050175291445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14801404640815,14828808176660), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094)⟩,⟨powerIntervalFromScaled (8021823249994801/62500000000000000:ℚ) (487330693460,489551368703), powerIntervalFromScaled (3928105930231779/25000000000000000:ℚ) (656315419876,659010848180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20269371613023,20337035410999), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522)⟩,⟨powerIntervalFromScaled (9741811500288221/25000000000000000:ℚ) (2498236448209,2503455950584), powerIntervalFromScaled (26714505702680199/62500000000000000:ℚ) (2862515487617,2867908601475)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21559301468940,21637567411458), powerIntervalFromScaled (12384391257/8565824000:ℚ) (21848604172026,21929299140655)⟩,⟨powerIntervalFromScaled (123450111082450911/250000000000000000:ℚ) (3539975742007,3545511758945), powerIntervalFromScaled (278785491586321949/500000000000000000:ℚ) (4232826140072,4238305524689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15158154493841,15187924671069)⟩,⟨powerIntervalFromScaled (58283231892978051/500000000000000000:ℚ) (422939415009,424957281471), powerIntervalFromScaled (42536861835524089/250000000000000000:ℚ) (737916545668,740816454537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822)⟩,⟨powerIntervalFromScaled (95387609802950911/250000000000000000:ℚ) (2421981412601,2427154811772), powerIntervalFromScaled (224601024194671949/500000000000000000:ℚ) (3079634291873,3085097049089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (21848604172026,21929299140655), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22139944933601,22223104454895)⟩,⟨powerIntervalFromScaled (248619531222124663/500000000000000000:ℚ) (3576313932597,3581851731985), powerIntervalFromScaled (562059838395111979/1000000000000000000:ℚ) (4283072808636,4288541083755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15158154493841,15187924671069), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773)⟩,⟨powerIntervalFromScaled (117263629517088021/1000000000000000000:ℚ) (426667371491,428697363076), powerIntervalFromScaled (85902952687125337/500000000000000000:ℚ) (748526183616,751451644733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061)⟩,⟨powerIntervalFromScaled (194881562926674663/500000000000000000:ℚ) (2499091948357,2504311947878), powerIntervalFromScaled (458585774111711979/1000000000000000000:ℚ) (3174777573853,3180263488433)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22139944933601,22223104454895), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22433325282379,22518985039202)⟩,⟨powerIntervalFromScaled (250126590207748249/500000000000000000:ℚ) (3608263807332,3613802714702), powerIntervalFromScaled (566123225978069129/1000000000000000000:ℚ) (4328720499634,4334177913030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15640809101969,15673844451995)⟩,⟨powerIntervalFromScaled (118390832742630871/1000000000000000000:ℚ) (432717002403,434766565866), powerIntervalFromScaled (86946518923101751/500000000000000000:ℚ) (761946957244,764904416398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056)⟩,⟨powerIntervalFromScaled (198819450780648249/500000000000000000:ℚ) (2573762796702,2579024506462), powerIntervalFromScaled (467633204363469129/1000000000000000000:ℚ) (3267385013721,3272889345343)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22433325282379,22518985039202), powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493)⟩,⟨powerIntervalFromScaled (125710331853301279/250000000000000000:ℚ) (3635770933564,3641310453668), powerIntervalFromScaled (569759502170738213/1000000000000000000:ℚ) (4369701337686,4375148382695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15640809101969,15673844451995), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979)⟩,⟨powerIntervalFromScaled (119949690380661787/1000000000000000000:ℚ) (441128136458,443204699987), powerIntervalFromScaled (44102572656948721/250000000000000000:ℚ) (778234837540,781230652158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101)⟩,⟨powerIntervalFromScaled (101294102623676279/250000000000000000:ℚ) (2645883023316,2651181920721), powerIntervalFromScaled (476342821031538213/1000000000000000000:ℚ) (3357336862080,3362855299057)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493), powerIntervalFromScaled (38084658023/25697472000:ℚ) (23026210814693,23116978712685)⟩,⟨powerIntervalFromScaled (505002061896635179/1000000000000000000:ℚ) (3658786690804,3664326482857), powerIntervalFromScaled (286483528133694931/500000000000000000:ℚ) (4405953054867,4411390445856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16131463141240,16167890283598)⟩,⟨powerIntervalFromScaled (60970893320655069/500000000000000000:ℚ) (451952130216,454063083567), powerIntervalFromScaled (179359080616264821/1000000000000000000:ℚ) (797454825495,800495239686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239)⟩,⟨powerIntervalFromScaled (412374325146335179/1000000000000000000:ℚ) (2715347393458,2720679309718), powerIntervalFromScaled (242356569011394931/500000000000000000:ℚ) (3444518810790,3450047456206)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (23026210814693,23116978712685), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23325719014255,23419095126796)⟩,⟨powerIntervalFromScaled (506733970455806661/1000000000000000000:ℚ) (3677268247745,3682808100395), powerIntervalFromScaled (575744309278423367/1000000000000000000:ℚ) (4437418955686,4442847603242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16131463141240,16167890283598), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516)⟩,⟨powerIntervalFromScaled (124368674349576633/1000000000000000000:ℚ) (465251620448,467404293864), powerIntervalFromScaled (182740796889493339/1000000000000000000:ℚ) (819680718763,822771837563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536)⟩,⟨powerIntervalFromScaled (419231345198506661/1000000000000000000:ℚ) (2782056151267,2787417257269), powerIntervalFromScaled (492742699952423367/1000000000000000000:ℚ) (3528821791214,3534357148704)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23325719014255,23419095126796), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23930873759575,24029575355956)⟩,⟨powerIntervalFromScaled (119687602105756493/250000000000000000:ℚ) (3382339914041,3387861623325), powerIntervalFromScaled (608717902172513563/1000000000000000000:ℚ) (4816433223057,4821730843946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516), powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868)⟩,⟨powerIntervalFromScaled (101816730936286437/1000000000000000000:ℚ) (346584641429,348342562847), powerIntervalFromScaled (53960515022143507/250000000000000000:ℚ) (1047247474033,1050809298661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559)⟩,⟨powerIntervalFromScaled (99115234537781493/250000000000000000:ℚ) (2562549676168,2567805332885), powerIntervalFromScaled (536490038232813563/1000000000000000000:ℚ) (3999414423822,4004933474404)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23930873759575,24029575355956), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24544222846338,24648396346959)⟩,⟨powerIntervalFromScaled (119695262753833097/250000000000000000:ℚ) (3382658523661,3388180272845), powerIntervalFromScaled (612524312270659363/1000000000000000000:ℚ) (4860823014320,4866102283811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422)⟩,⟨powerIntervalFromScaled (108449625783040637/1000000000000000000:ℚ) (380318063408,382193664799), powerIntervalFromScaled (56514738553866903/250000000000000000:ℚ) (1121009557120,1124707057493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007)⟩,⟨powerIntervalFromScaled (101795616331083097/250000000000000000:ℚ) (2665184672149,2670493016721), powerIntervalFromScaled (551429836575459363/1000000000000000000:ℚ) (4164392972822,4169886042536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24544222846338,24648396346959), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25165778021406,25275571053732)⟩,⟨powerIntervalFromScaled (477069098602044223/1000000000000000000:ℚ) (3364873068078,3370392520774), powerIntervalFromScaled (122917219864520247/200000000000000000:ℚ) (4884921705418,4890190756434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464)⟩,⟨powerIntervalFromScaled (23368920220839753/200000000000000000:ℚ) (424425442230,426448147895), powerIntervalFromScaled (238034467742755777/1000000000000000000:ℚ) (1209489327713,1213339957042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377)⟩,⟨powerIntervalFromScaled (416514894989444223/1000000000000000000:ℚ) (2755567022958,2760916829625), powerIntervalFromScaled (112997121777420247/200000000000000000:ℚ) (4315924993660,4321385525083)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25165778021406,25275571053732), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26433553016396,26555032767922)⟩,⟨powerIntervalFromScaled (202700161523463277/500000000000000000:ℚ) (2648035211565,2653335172828), powerIntervalFromScaled (339641950340592781/500000000000000000:ℚ) (5660180060558,5665029516748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299)⟩,⟨powerIntervalFromScaled (36555964040557219/500000000000000000:ℚ) (212879397296,214116128070), powerIntervalFromScaled (159991323503836723/500000000000000000:ℚ) (1869370977747,1874094196481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914)⟩,⟨powerIntervalFromScaled (178122432261963277/500000000000000000:ℚ) (2189320172583,2194330055506), powerIntervalFromScaled (326878457790192781/500000000000000000:ℚ) (5349935068004,5354972932626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26433553016396,26555032767922), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (193987650819687231/500000000000000000:ℚ) (2482239827428,2487449952478), powerIntervalFromScaled (676263196446143939/1000000000000000000:ℚ) (5623175966185,5628049265993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (179006649033012769/500000000000000000:ℚ) (2205333289129,2210355576386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (181341908773737231/500000000000000000:ℚ) (2247804059539,2252858401481), powerIntervalFromScaled (676263196446143939/1000000000000000000:ℚ) (5623175966185,5628049265993)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T14Pack4Fast.wy smallRowParametersB2T14Pack4Fast.wz smallRowParametersB2T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8570405273129/8000000000000:ℚ),(3226429273129/8000000000000:ℚ),(-4637/62500:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265272005632517783/250000000000000000:ℚ) (10910415176404,10911847928553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1027036109663,1038068842461), powerIntervalFromScaled (379754819/3212184000:ℚ) (105890532565,108175797040)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (243466809304742783/250000000000000000:ℚ) (9617786052539,9618350073369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (12240313/200761500:ℚ) (25839776619,26572819288)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265272005632517783/250000000000000000:ℚ) (10910415176404,10911847928553)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB2T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290), powerIntervalFromScaled (1530954473/12848736000:ℚ) (107670562857,109985634528)⟩,⟨powerIntervalFromScaled (214317458403426071/250000000000000000:ℚ) (7972035284547,7974754575789), powerIntervalFromScaled (197617250182419081/200000000000000000:ℚ) (9825159280614,9825420063042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (105890532565,108175797040), powerIntervalFromScaled (3002232961/12848736000:ℚ) (451943228206,458561979646)⟩,⟨powerIntervalFromScaled (205603049775476071/250000000000000000:ℚ) (7499588625443,7502836452261), powerIntervalFromScaled (195500773642639081/200000000000000000:ℚ) (9670688454877,9671175750051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (25839776619,26572819288), powerIntervalFromScaled (306312941/1606092000:ℚ) (293252141923,298151668210)⟩,⟨powerIntervalFromScaled (209613307561376071/250000000000000000:ℚ) (7715853204223,7718864479413), powerIntervalFromScaled (197101788761559081/200000000000000000:ℚ) (9787466144650,9787782538280)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (107670562857,109985634528), powerIntervalFromScaled (1515040877/8565824000:ℚ) (249750050143,254114257217)⟩,⟨powerIntervalFromScaled (961305549956383611/1000000000000000000:ℚ) (9435767425870,9436592077488), powerIntervalFromScaled (798633767169257/781250000000000:ℚ) (10328679288522,10329182680391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (451943228206,458561979646), powerIntervalFromScaled (7487679607/25697472000:ℚ) (723257745905,732231697391)⟩,⟨powerIntervalFromScaled (913493805938983611/1000000000000000000:ℚ) (8753273851134,8755027912716), powerIntervalFromScaled (6173899721510931/6250000000000000:ℚ) (9821321085265,9821587540389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (293252141923,298151668210), powerIntervalFromScaled (821016319/3212184000:ℚ) (547122315433,554637098084)⟩,⟨powerIntervalFromScaled (931253265869683611/1000000000000000000:ℚ) (9004863886275,9006284324381), powerIntervalFromScaled (3136540825218903/3125000000000000:ℚ) (10054315985647,10054398063311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (249750050143,254114257217), powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401)⟩,⟨powerIntervalFromScaled (985667142859091117/1000000000000000000:ℚ) (9789778468998,9790091457373), powerIntervalFromScaled (1043857476494634071/1000000000000000000:ℚ) (10651062818755,10652075301946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (723257745905,732231697391), powerIntervalFromScaled (747574441/2141456000:ℚ) (1062853644787,1074098260610)⟩,⟨powerIntervalFromScaled (924500848238191117/1000000000000000000:ℚ) (8908936394373,8910485300340), powerIntervalFromScaled (996506706918434071/1000000000000000000:ℚ) (9948631654499,9948708752705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (547122315433,554637098084), powerIntervalFromScaled (257351689/803046000:ℚ) (885779157967,895916616093)⟩,⟨powerIntervalFromScaled (942319012689891117/1000000000000000000:ℚ) (9162778270122,9163983889229), powerIntervalFromScaled (1014120249965634071/1000000000000000000:ℚ) (10208180809610,10208497790979)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401), powerIntervalFromScaled (265487967/1007744000:ℚ) (583551973656,591388120016)⟩,⟨powerIntervalFromScaled (252218012291777167/250000000000000000:ℚ) (10130644400849,10130842567397), powerIntervalFromScaled (518912418308134799/500000000000000000:ℚ) (10560732467281,10561600800708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1062853644787,1074098260610), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1258776293660,1271083698426)⟩,⟨powerIntervalFromScaled (235225622831527167/250000000000000000:ℚ) (9142514649559,9143748064524), powerIntervalFromScaled (488558673033534799/500000000000000000:ℚ) (9665061265687,9665556742820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (885779157967,895916616093), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1087717664726,1099106002882)⟩,⟨powerIntervalFromScaled (239525065220127167/250000000000000000:ℚ) (9389501649641,9390391711827), powerIntervalFromScaled (497412397374534799/500000000000000000:ℚ) (9923929649407,9924043680821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (583551973656,591388120016), powerIntervalFromScaled (7511550001/25697472000:ℚ) (728177763827,737189297063)⟩,⟨powerIntervalFromScaled (1009005550302282431/1000000000000000000:ℚ) (10132614391494,10132815565745), powerIntervalFromScaled (1037442752454191743/1000000000000000000:ℚ) (10555019572644,10555878828504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1258776293660,1271083698426), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1472362089925,1485664210633)⟩,⟨powerIntervalFromScaled (934158058945282431/1000000000000000000:ℚ) (9046231691619,9047596254329), powerIntervalFromScaled (969920320453791743/1000000000000000000:ℚ) (9560475256747,9561121903355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1087717664726,1099106002882), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1311772548546,1324341679722)⟩,⟨powerIntervalFromScaled (950290312036382431/1000000000000000000:ℚ) (9277076996216,9278124573471), powerIntervalFromScaled (987026183347191743/1000000000000000000:ℚ) (9809650162671,9809933853093)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (728177763827,737189297063), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392)⟩,⟨powerIntervalFromScaled (197448591609526319/200000000000000000:ℚ) (9812821005153,9813100015025), powerIntervalFromScaled (1041425760747474469/1000000000000000000:ℚ) (10614621706186,10615575896707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1472362089925,1485664210633), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1953192539534,1968225672368)⟩,⟨powerIntervalFromScaled (179687404750006319/200000000000000000:ℚ) (8541769509370,8543795642358), powerIntervalFromScaled (967007328137674469/1000000000000000000:ℚ) (9518247929030,9518955125235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1311772548546,1324341679722), powerIntervalFromScaled (144618763/321218400:ℚ) (1827231634556,1841871649665)⟩,⟨powerIntervalFromScaled (182214485204066319/200000000000000000:ℚ) (8719148678052,8720947161538), powerIntervalFromScaled (983066282275574469/1000000000000000000:ℚ) (9751785091200,9752153926527)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392), powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717)⟩,⟨powerIntervalFromScaled (916303117490098363/1000000000000000000:ℚ) (8792919749567,8794621951717), powerIntervalFromScaled (510400670441312769/500000000000000000:ℚ) (10307159419634,10307629364033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1953192539534,1968225672368), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (466185373023412769/500000000000000000:ℚ) (9020770977527,9022169963684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1827231634556,1841871649665), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (472483418272312769/500000000000000000:ℚ) (9200694454109,9201847882349)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450)⟩,⟨powerIntervalFromScaled (132683178651/200000000000:ℚ) (5466666793989,5471636861701), powerIntervalFromScaled (247804258226422833/250000000000000000:ℚ) (9871009408157,9871202252019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (306420629/377904000:ℚ) (6397860526847,6411289726801)⟩,⟨powerIntervalFromScaled (4865610273199/10000000000000:ℚ) (3463862018947,3469392476204), powerIntervalFromScaled (218500607042697833/250000000000000000:ℚ) (8202084920734,8204531454838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (674132563/803046000:ℚ) (6888590993860,6900655562834)⟩,⟨powerIntervalFromScaled (2188122218583/5000000000000:ℚ) (2963533632189,2968962122915), powerIntervalFromScaled (218500607042697833/250000000000000000:ℚ) (8202084920734,8204531454838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246)⟩,⟨powerIntervalFromScaled (334594671066465929/1000000000000000000:ℚ) (1996344734720,2001190869694), powerIntervalFromScaled (231128695328023929/250000000000000000:ℚ) (8909133993837,8910682636765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6397860526847,6411289726801), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291)⟩,⟨powerIntervalFromScaled (95595301161965929/1000000000000000000:ℚ) (315871460203,317517932004), powerIntervalFromScaled (186831387562198929/250000000000000000:ℚ) (6513953534291,6518156363306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6888590993860,6900655562834), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174563125886873929/250000000000000000:ℚ) (5894317054694,5899007307404)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456)⟩,⟨powerIntervalFromScaled (4583486270382217/250000000000000000:ℚ) (27799502465,28046787336), powerIntervalFromScaled (222295498498523721/250000000000000000:ℚ) (8412588577336,8414777024496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (162496188336723721/250000000000000000:ℚ) (5304567103052,5309630287937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (133775086410017783/250000000000000000:ℚ) (3984177170200,3989698110157)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958)⟩,⟨powerIntervalFromScaled (32548311202655069/500000000000000000:ℚ) (179438742633,180527615472), powerIntervalFromScaled (612372260468155777/1000000000000000000:ℚ) (4859047307124,4864327322464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20039293562971,20105106643796)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (310341339636755777/1000000000000000000:ℚ) (1787069089508,1791705748467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23230254798585,23322797579787)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296774471488794931/500000000000000000:ℚ) (4640838029739,4646202156626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292893739747562769/500000000000000000:ℚ) (4551803665347,4557197718344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20039293562971,20105106643796), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23737548848999,23834541142206)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (203617369054792781/500000000000000000:ℚ) (2665688225815,2670996814028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23230254798585,23322797579787), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (33822739929137231/500000000000000000:ℚ) (189873616489,191009563191), powerIntervalFromScaled (405293387965992781/500000000000000000:ℚ) (7341425859998,7344840766213)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB2T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3069872444446,3086940199402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (163553644137794931/500000000000000000:ℚ) (1930947711295,1935732108873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1027036109663,1038068842461), powerIntervalFromScaled (49037531/100380750:ℚ) (2174255011061,2189886962804)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206972787016294931/500000000000000000:ℚ) (2730587476638,2735926276777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (322836769/535364000:ℚ) (3404952468054,3422218348051)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171110917402662769/500000000000000000:ℚ) (2063676142396,2068582470200)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3069872444446,3086940199402), powerIntervalFromScaled (19124323/30232320:ℚ) (3770284180353,3787589813645)⟩,⟨powerIntervalFromScaled (34032454452701279/250000000000000000:ℚ) (531423373045,533775395744), powerIntervalFromScaled (406308080414842599/1000000000000000000:ℚ) (2656766078775,2662070328845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2174255011061,2189886962804), powerIntervalFromScaled (120138137/214145600:ℚ) (2919508882491,2936432915186)⟩,⟨powerIntervalFromScaled (55311376914176279/250000000000000000:ℚ) (1086057904066,1089692058173), powerIntervalFromScaled (495869823753342599/1000000000000000000:ℚ) (3561830016222,3567367172062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3404952468054,3422218348051), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4336388380887,4353432305323)⟩,⟨powerIntervalFromScaled (19886392160751279/250000000000000000:ℚ) (241011978530,242366875138), powerIntervalFromScaled (372800078054042599/1000000000000000000:ℚ) (2340679921822,2345800181525)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3770284180353,3787589813645), powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779)⟩,⟨powerIntervalFromScaled (254911603829550969/1000000000000000000:ℚ) (1337780010589,1341835505665), powerIntervalFromScaled (123257983734392783/250000000000000000:ℚ) (3531870663254,3537406206263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2919508882491,2936432915186), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (331404012103850969/1000000000000000000:ℚ) (1968391237687,1973211384558), powerIntervalFromScaled (144527366180942783/250000000000000000:ℚ) (4464272367295,4469693287541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4336388380887,4353432305323), powerIntervalFromScaled (120138137/160609200:ℚ) (5388021374138,5403687247463)⟩,⟨powerIntervalFromScaled (170974345861150969/1000000000000000000:ℚ) (743200387838,746113050867), powerIntervalFromScaled (109105378721042783/250000000000000000:ℚ) (2951552849872,2956977419310)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4965112718506,4981460319029)⟩,⟨powerIntervalFromScaled (92530591290901071/250000000000000000:ℚ) (2315979093951,2321082373413), powerIntervalFromScaled (479090822999818553/1000000000000000000:ℚ) (3385879950956,3391402101020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4257964308805,4275066280134)⟩,⟨powerIntervalFromScaled (110190442263276071/250000000000000000:ℚ) (2994853458167,3000291856149), powerIntervalFromScaled (555628139424818553/1000000000000000000:ℚ) (4211137635952,4216621539242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5388021374138,5403687247463), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5959419007422,5973918624551)⟩,⟨powerIntervalFromScaled (67719133652851071/250000000000000000:ℚ) (1462886786611,1467124165530), powerIntervalFromScaled (395034655002918553/1000000000000000000:ℚ) (2548993803084,2554242043434)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4965112718506,4981460319029), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5181251860013,5197271277898)⟩,⟨powerIntervalFromScaled (41250047946579091/100000000000000000:ℚ) (2716569997908,2721902471155), powerIntervalFromScaled (465632375833363913/1000000000000000000:ℚ) (3246831561720,3252332150914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4257964308805,4275066280134), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4507146916600,4524041595355)⟩,⟨powerIntervalFromScaled (47982344772009091/100000000000000000:ℚ) (3393502681491,3399025761780), powerIntervalFromScaled (536347216803463913/1000000000000000000:ℚ) (3997847602097,4003366850996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5959419007422,5973918624551), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6256596658909,6270386589410)⟩,⟨powerIntervalFromScaled (30518894831459091/100000000000000000:ℚ) (1743575987737,1748164613649), powerIntervalFromScaled (366201746941763913/1000000000000000000:ℚ) (2279964858176,2285042668126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5181251860013,5197271277898), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680)⟩,⟨powerIntervalFromScaled (83770674256831407/200000000000000000:ℚ) (2778365522746,2783725077302), powerIntervalFromScaled (93993547093679081/200000000000000000:ℚ) (3291418897931,3296927358991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4507146916600,4524041595355), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4763860341062,4780473890516)⟩,⟨powerIntervalFromScaled (96519660560111407/200000000000000000:ℚ) (3422423935062,3427950310832), powerIntervalFromScaled (107475645961939081/200000000000000000:ℚ) (4009162740362,4014680536345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6256596658909,6270386589410), powerIntervalFromScaled (878544601/1070728000:ℚ) (6561457404145,6574450612171)⟩,⟨powerIntervalFromScaled (60640126127011407/200000000000000000:ℚ) (1726884002957,1731453762726), powerIntervalFromScaled (72486651115759081/200000000000000000:ℚ) (2245519021778,2250571670059)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5628218944344,5643427509749)⟩,⟨powerIntervalFromScaled (422374224703183611/1000000000000000000:ℚ) (2812804712535,2818178458865), powerIntervalFromScaled (471480730623807863/1000000000000000000:ℚ) (3307025229372,3312536230312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4763860341062,4780473890516), powerIntervalFromScaled (3101375929/4282912000:ℚ) (5028130088376,5044386475941)⟩,⟨powerIntervalFromScaled (482278328083983611/1000000000000000000:ℚ) (3419084949932,3424610964076), powerIntervalFromScaled (535323007055407863/1000000000000000000:ℚ) (3986617282003,3992137925281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6561457404145,6574450612171), powerIntervalFromScaled (431016251/513949440:ℚ) (6874023586740,6886131081799)⟩,⟨powerIntervalFromScaled (298103867498183611/1000000000000000000:ℚ) (1684332404675,1688852965277), powerIntervalFromScaled (355563300747107863/1000000000000000000:ℚ) (2183158624728,2188163687776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5628218944344,5643427509749), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132)⟩,⟨powerIntervalFromScaled (423084372787033143/1000000000000000000:ℚ) (2819767481030,2825144019200), powerIntervalFromScaled (2938727398924681/6250000000000000:ℚ) (3293775855498,3299284707272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (5028130088376,5044386475941), powerIntervalFromScaled (190739977/256974720:ℚ) (5299981101187,5315802141071)⟩,⟨powerIntervalFromScaled (478883699093133143/1000000000000000000:ℚ) (3383725888071,3389247770590), powerIntervalFromScaled (3313782933904681/6250000000000000:ℚ) (3930653970880,3936180850410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6874023586740,6886131081799), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7194317124910,7205447994662)⟩,⟨powerIntervalFromScaled (289919113734033143/1000000000000000000:ℚ) (1616716431686,1621155464491), powerIntervalFromScaled (2160099497427181/6250000000000000:ℚ) (2093867883384,2098800120950)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6094853322918,6109037916380)⟩,⟨powerIntervalFromScaled (421006882661191117/1000000000000000000:ℚ) (2799413923432,2804782227510), powerIntervalFromScaled (466141911106497991/1000000000000000000:ℚ) (3252061801817,3257563361873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5299981101187,5315802141071), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5579437784695,5594743178721)⟩,⟨powerIntervalFromScaled (472436356427091117/1000000000000000000:ℚ) (3316894558784,3322407108681), powerIntervalFromScaled (522050966722597991/1000000000000000000:ℚ) (3842011088024,3847545385129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7194317124910,7205447994662), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7522359528512,7532420970332)⟩,⟨powerIntervalFromScaled (278668577265991117/1000000000000000000:ℚ) (1525236034243,1529557946859), powerIntervalFromScaled (332617364350297991/1000000000000000000:ℚ) (1979006577568,1983836663380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6094853322918,6109037916380), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069)⟩,⟨powerIntervalFromScaled (41616686217255097/100000000000000000:ℚ) (2752179098146,2757527432071), powerIntervalFromScaled (459347149217134071/1000000000000000000:ℚ) (3182537902363,3188025514708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5579437784695,5594743178721), powerIntervalFromScaled (1557/2000:ℚ) (5866524030958,5881231407643)⟩,⟨powerIntervalFromScaled (46296031081515097/100000000000000000:ℚ) (3219447771473,3224943070092), powerIntervalFromScaled (510888703039434071/1000000000000000000:ℚ) (3721725733172,3727265160431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7522359528512,7532420970332), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7858171915058,7867069266439)⟩,⟨powerIntervalFromScaled (26437652493555097/100000000000000000:ℚ) (1411518312854,1415683044164), powerIntervalFromScaled (316596528657734071/1000000000000000000:ℚ) (1840330574994,1845023886775)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960)⟩,⟨powerIntervalFromScaled (102147965018177167/250000000000000000:ℚ) (2678772304848,2684087173561), powerIntervalFromScaled (224922564039134799/500000000000000000:ℚ) (3086124931839,3091589407931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5866524030958,5881231407643), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6161263241530,6175288193558)⟩,⟨powerIntervalFromScaled (112620510453227167/250000000000000000:ℚ) (3092557653964,3098023813321), powerIntervalFromScaled (248375153724984799/500000000000000000:ℚ) (3571141681176,3576679260902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7858171915058,7867069266439), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8201775024785,8209411792647)⟩,⟨powerIntervalFromScaled (61767420476002167/250000000000000000:ℚ) (1277654824288,1281616729661), powerIntervalFromScaled (148792759519984799/500000000000000000:ℚ) (1680023939935,1684539429373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847)⟩,⟨powerIntervalFromScaled (398312402723882431/1000000000000000000:ℚ) (2580180950759,2585446092035), powerIntervalFromScaled (437672864022391743/1000000000000000000:ℚ) (2964016208370,2969444855513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6161263241530,6175288193558), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6463678348616,6476934468789)⟩,⟨powerIntervalFromScaled (435031033129682431/1000000000000000000:ℚ) (2937723499252,2943143451333), powerIntervalFromScaled (479671625666791743/1000000000000000000:ℚ) (3391922569347,3397445458929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8201775024785,8209411792647), powerIntervalFromScaled (397992053/428291200:ℚ) (8553189234845,8559467123811)⟩,⟨powerIntervalFromScaled (226777767627482431/1000000000000000000:ℚ) (1126259419249,1129966291277), powerIntervalFromScaled (275620447341291743/1000000000000000000:ℚ) (1500746683705,1505035860300)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938)⟩,⟨powerIntervalFromScaled (71877049238606319/200000000000000000:ℚ) (2217781976861,2222813786280), powerIntervalFromScaled (431054543510274469/1000000000000000000:ℚ) (2898289531677,2903695777817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6463678348616,6476934468789), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7091625751817,7103077158526)⟩,⟨powerIntervalFromScaled (76990375026846319/200000000000000000:ℚ) (2453824165947,2459017250157), powerIntervalFromScaled (467875702268574469/1000000000000000000:ℚ) (3269878889422,3275383661874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8553189234845,8559467123811), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9279530728810,9282788900216)⟩,⟨powerIntervalFromScaled (33396140193046319/200000000000000000:ℚ) (717793350351,720644159655), powerIntervalFromScaled (258924613645674469/1000000000000000000:ℚ) (1368889231594,1372991540021)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (196439729665712769/500000000000000000:ℚ) (2528553877682,2533790730021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7091625751817,7103077158526), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (209263712409262769/500000000000000000:ℚ) (2775184163974,2780542375246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9279530728810,9282788900216), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (31280378334798363/1000000000000000000:ℚ) (61023152151,61493176197), powerIntervalFromScaled (99868463559612769/500000000000000000:ℚ) (934299022292,937637700027)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036)⟩,⟨powerIntervalFromScaled (102194390241/2500000000000:ℚ) (90474899306,91117759655), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3026903284833/10000000000000:ℚ) (1722608307917,1727173196064)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11518314927778,11525997448941)⟩,⟨powerIntervalFromScaled (33947773596965929/1000000000000000000:ℚ) (68833167987,69350778839), powerIntervalFromScaled (137081768214208883/1000000000000000000:ℚ) (536901539824,539269486051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448), powerIntervalFromScaled (473147337/428291200:ℚ) (12351092316787,12363400565316)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72698554166808883/1000000000000000000:ℚ) (211110400266,212339520219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15223322394774,15253529223603)⟩,⟨powerIntervalFromScaled (204509308340591117/1000000000000000000:ℚ) (967336867890,970742842878), powerIntervalFromScaled (338805403869234071/1000000000000000000:ℚ) (2033427934788,2038307637235)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11518314927778,11525997448941), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127)⟩,⟨powerIntervalFromScaled (749914111309/390625000000000:ℚ) (1004075442,1018081881), powerIntervalFromScaled (116831531544116389/1000000000000000000:ℚ) (424355577014,426378055342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12351092316787,12363400565316), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13226049556148,13243504679112)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (637429663584681/6250000000000000:ℚ) (347446723829,349207712418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15223322394774,15253529223603), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16198807021714,16235705280060)⟩,⟨powerIntervalFromScaled (253669215155483611/1000000000000000000:ℚ) (1328195468184,1332236321855), powerIntervalFromScaled (2507555039177181/6250000000000000:ℚ) (2607840644985,2613120300479)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12537974474088,12551358028360)⟩,⟨powerIntervalFromScaled (2430255138860919/200000000000000000:ℚ) (15175451691,15324394299), powerIntervalFromScaled (15086655738808593/200000000000000000:ℚ) (222900766711,224180198699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13226049556148,13243504679112), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13675406353874,13695612744900)⟩,⟨powerIntervalFromScaled (5574129493391407/200000000000000000:ℚ) (51490351779,51900214284), powerIntervalFromScaled (20454839191939081/200000000000000000:ℚ) (348878815657,350644892297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16198807021714,16235705280060), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16698565327745,16739000924285)⟩,⟨powerIntervalFromScaled (65029278804711407/200000000000000000:ℚ) (1913936388151,1918704184094), powerIntervalFromScaled (81322602779639081/200000000000000000:ℚ) (2659701014274,2665006696345)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12537974474088,12551358028360), powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738)⟩,⟨powerIntervalFromScaled (2890332742236087/1000000000000000000:ℚ) (1833503445,1857396303), powerIntervalFromScaled (6935494533560909/100000000000000000:ℚ) (196977148378,198144641595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13675406353874,13695612744900), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14132702007505,14155780220575)⟩,⟨powerIntervalFromScaled (4438824264299091/100000000000000000:ℚ) (102137869908,102844834245), powerIntervalFromScaled (122341669741463913/1000000000000000000:ℚ) (454134997015,456252838016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16698565327745,16739000924285), powerIntervalFromScaled (331943657/256974720:ℚ) (17206352751579,17250455293826)⟩,⟨powerIntervalFromScaled (34670414003009091/100000000000000000:ℚ) (2103577752156,2108518182683), powerIntervalFromScaled (431809177066563913/1000000000000000000:ℚ) (2905759927476,2911168831754)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (29/64:ℚ) (1852441026824,1867162905254)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13064963980117,13081450343511)⟩,⟨powerIntervalFromScaled (13398173232181447/1000000000000000000:ℚ) (17521711560,17689854829), powerIntervalFromScaled (24722694077894163/500000000000000000:ℚ) (119714674722,120514501098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14132702007505,14155780220575), powerIntervalFromScaled (10161559929/8565824000:ℚ) (14364331536597,14388891330860)⟩,⟨powerIntervalFromScaled (37511053543955837/500000000000000000:ℚ) (221114973301,222386846749), powerIntervalFromScaled (117345925502718553/1000000000000000000:ℚ) (427108124569,429139546438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17206352751579,17250455293826), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17463261647455,17509246695598)⟩,⟨powerIntervalFromScaled (191193590747655837/500000000000000000:ℚ) (2429802259378,2434980551440), powerIntervalFromScaled (429381461976518553/1000000000000000000:ℚ) (2881749079996,2887149337423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1852441026824,1867162905254), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13064963980117,13081450343511), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13243175975067,13260734644888)⟩,⟨powerIntervalFromScaled (1314307208139457/125000000000000000:ℚ) (12264997920,12389344274), powerIntervalFromScaled (2965116261876603/62500000000000000:ℚ) (112644420575,113407397712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10161559929/8565824000:ℚ) (14364331536597,14388891330860), powerIntervalFromScaled (614351017/513949440:ℚ) (14597951312136,14624023378805)⟩,⟨powerIntervalFromScaled (5155930966123397/62500000000000000:ℚ) (254277406372,255686262046), powerIntervalFromScaled (15726801965823043/125000000000000000:ℚ) (473232906418,475410340262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17463261647455,17509246695598), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17722182919452,17770083389778)⟩,⟨powerIntervalFromScaled (24524244158985897/62500000000000000:ℚ) (2523899371788,2529133596188), powerIntervalFromScaled (55052552102985543/125000000000000000:ℚ) (2991440634960,2996877977407)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13243175975067,13260734644888), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13422664018125,13441314175490)⟩,⟨powerIntervalFromScaled (506191743416151/62500000000000000:ℚ) (8353102184,8442666988), powerIntervalFromScaled (22953856289582587/500000000000000000:ℚ) (107324689729,108059500636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14597951312136,14624023378805), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14833563152441,14861178364709)⟩,⟨powerIntervalFromScaled (44784910563867413/500000000000000000:ℚ) (287010880569,288548516826), powerIntervalFromScaled (8367959439202599/62500000000000000:ℚ) (518590124268,520904508997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17722182919452,17770083389778), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17983118244757,18032967223102)⟩,⟨powerIntervalFromScaled (200996490929667413/500000000000000000:ℚ) (2615345507311,2620629024551), powerIntervalFromScaled (28191639804158849/62500000000000000:ℚ) (3098461699669,3103929386226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13422664018125,13441314175490), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (769317256126531/125000000000000000:ℚ) (5576518292,5639739674), powerIntervalFromScaled (11211300280248929/250000000000000000:ℚ) (103689062039,104404395160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14833563152441,14861178364709), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (24061178077651071/250000000000000000:ℚ) (319034515302,320692666174), powerIntervalFromScaled (17695286127960969/125000000000000000:ℚ) (562925795529,565368249301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17983118244757,18032967223102), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (102800055385551071/250000000000000000:ℚ) (2703977220759,2709303917329), powerIntervalFromScaled (57664558071673469/125000000000000000:ℚ) (3202638322577,3208130200142)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13785472134131,13806363197206)⟩,⟨powerIntervalFromScaled (1170831826632217/250000000000000000:ℚ) (3730434924,3775010212), powerIntervalFromScaled (2212825812457879/50000000000000000:ℚ) (101692104719,102396657554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15310770240352,15341565086032)⟩,⟨powerIntervalFromScaled (5125873096087121/50000000000000000:ℚ) (350100761805,351871172853), powerIntervalFromScaled (37209215394017783/250000000000000000:ℚ) (606009746924,608571596946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18511037713258,18564883638845)⟩,⟨powerIntervalFromScaled (21000375229237121/50000000000000000:ℚ) (2789639679749,2795003950551), powerIntervalFromScaled (117792179214342783/250000000000000000:ℚ) (3303804915135,3309315401073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13785472134131,13806363197206), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119)⟩,⟨powerIntervalFromScaled (737564877072489/200000000000000000:ℚ) (2624341455,2657105745), powerIntervalFromScaled (44143786850098897/1000000000000000000:ℚ) (101311122385,102013611838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15310770240352,15341565086032), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15552369064825,15584800757033)⟩,⟨powerIntervalFromScaled (108386023772001103/1000000000000000000:ℚ) (379989855988,381864334863), powerIntervalFromScaled (31141754061207511/200000000000000000:ℚ) (647632561981,650305362766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18511037713258,18564883638845), powerIntervalFromScaled (1017399767/755808000:ℚ) (18778025160447,18833919859888)⟩,⟨powerIntervalFromScaled (428412771062601103/1000000000000000000:ℚ) (2872186268396,2877582998324), powerIntervalFromScaled (96124136118307511/200000000000000000:ℚ) (3401803879291,3407327943291)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14153396045603,14176605895993)⟩,⟨powerIntervalFromScaled (792587909071111/250000000000000000:ℚ) (2100799114,2127739404), powerIntervalFromScaled (44509083749057091/1000000000000000000:ℚ) (102547348210,103256525150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15552369064825,15584800757033), powerIntervalFromScaled (125027083/100774400:ℚ) (15795967108127,15830067237519)⟩,⟨powerIntervalFromScaled (113848409092042909/1000000000000000000:ℚ) (408505752600,410476201918), powerIntervalFromScaled (40543945629078889/250000000000000000:ℚ) (687603201206,690378744178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18778025160447,18833919859888), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19047033269180,19105010497594)⟩,⟨powerIntervalFromScaled (436414018654242909/1000000000000000000:ℚ) (2951478238627,2956902783416), powerIntervalFromScaled (122417527130953889/250000000000000000:ℚ) (3496485277750,3502018422964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14153396045603,14176605895993), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414)⟩,⟨powerIntervalFromScaled (125326751283303/40000000000000000:ℚ) (2064638726,2091169936), powerIntervalFromScaled (708662857889171/15625000000000000:ℚ) (105426470341,106151135236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15795967108127,15830067237519), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16041566129796,16077366463844)⟩,⟨powerIntervalFromScaled (1857854427304579/15625000000000000:ℚ) (435473071575,437531509082), powerIntervalFromScaled (6729429098436697/40000000000000000:ℚ) (725747118567,728617435057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19047033269180,19105010497594), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19318063667029,19378157344680)⟩,⟨powerIntervalFromScaled (13875290607899783/31250000000000000:ℚ) (3027384402930,3032832569350), powerIntervalFromScaled (19932592621780697/40000000000000000:ℚ) (3587706541594,3593244785138)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14526443385561,14552050667362)⟩,⟨powerIntervalFromScaled (3578476345002381/1000000000000000000:ℚ) (2510626935,2542140971), powerIntervalFromScaled (11670442086018491/250000000000000000:ℚ) (109998456494,110747472775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16041566129796,16077366463844), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16289167878093,16326700360098)⟩,⟨powerIntervalFromScaled (30886740828831509/250000000000000000:ℚ) (460734759974,462873329334), powerIntervalFromScaled (173886492928597619/1000000000000000000:ℚ) (761904752467,764862111558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19318063667029,19378157344680), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19591117972014,19653362183460)⟩,⟨powerIntervalFromScaled (112799179259656509/250000000000000000:ℚ) (3099780863369,3105248888839), powerIntervalFromScaled (506552675264797619/1000000000000000000:ℚ) (3675332210714,3680872063583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14526443385561,14552050667362), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14714890703933,14741726429277)⟩,⟨powerIntervalFromScaled (450841879632601/100000000000000000:ℚ) (3527214876,3569662748), powerIntervalFromScaled (18942591743157/390625000000000:ℚ) (116336716151,117119018218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16289167878093,16326700360098), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16538774090161,16578070838269)⟩,⟨powerIntervalFromScaled (199655334985497/1562500000000000:ℚ) (484150274921,486361249449), powerIntervalFromScaled (17912602210287399/100000000000000000:ℚ) (795930304952,798967207261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19591117972014,19653362183460), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19866197792724,19930626785982)⟩,⟨powerIntervalFromScaled (2862340148642613/6250000000000000:ℚ) (3168550772567,3174035304237), powerIntervalFromScaled (51438161687417399/100000000000000000:ℚ) (3759233703263,3764772149731)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14714890703933,14741726429277), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14904621704532,14932705817117)⟩,⟨powerIntervalFromScaled (5925087456854883/1000000000000000000:ℚ) (5273258825,5333490874), powerIntervalFromScaled (25395045259181403/500000000000000000:ℚ) (124536706690,125361300164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16538774090161,16578070838269), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16790386492171,16831479798409)⟩,⟨powerIntervalFromScaled (65799124052218597/500000000000000000:ℚ) (505594155993,507869936977), powerIntervalFromScaled (183952310672345117/1000000000000000000:ℚ) (827690746912,830799915115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19866197792724,19930626785982), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20143304728437,20209952914145)⟩,⟨powerIntervalFromScaled (232170309180368597/500000000000000000:ℚ) (3233584123056,3239082196418), powerIntervalFromScaled (521799622245945117/1000000000000000000:ℚ) (3839289110925,3844823587464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14904621704532,14932705817117), powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425)⟩,⟨powerIntervalFromScaled (783052317456297/100000000000000000:ℚ) (7948695562,8034524126), powerIntervalFromScaled (53574758939349031/1000000000000000000:ℚ) (134714133559,135590086302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16790386492171,16831479798409), powerIntervalFromScaled (826156537/642436800:ℚ) (17044006799471,17086929128789)⟩,⟨powerIntervalFromScaled (135001719824550969/1000000000000000000:ℚ) (524954895769,527288006583), powerIntervalFromScaled (18836340416183703/100000000000000000:ℚ) (857065003499,860239370204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20143304728437,20209952914145), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20422440369227,20491342319830)⟩,⟨powerIntervalFromScaled (470293543451150969/1000000000000000000:ℚ) (3294777561961,3300286579020), powerIntervalFromScaled (52880472326593703/100000000000000000:ℚ) (3915383017275,3920911391031)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15287938472428,15318579563384)⟩,⟨powerIntervalFromScaled (10226718802157401/1000000000000000000:ℚ) (11774234722,11894336427), powerIntervalFromScaled (1776525670582691/31250000000000000:ℚ) (147002909566,147939332951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17044006799471,17086929128789), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17299636716728,17344420706058)⟩,⟨powerIntervalFromScaled (2156064478578967/15625000000000000:ℚ) (542134043923,544517120828), powerIntervalFromScaled (192357395465242599/1000000000000000000:ℚ) (883943285630,887175979088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20422440369227,20491342319830), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20703606296085,20774796745020)⟩,⟨powerIntervalFromScaled (7434866931322717/15625000000000000:ℚ) (3352034228451,3357551935492), powerIntervalFromScaled (535394999361442599/1000000000000000000:ℚ) (3987406336917,3992926883778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15287938472428,15318579563384), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15481526087476,15513475954886)⟩,⟨powerIntervalFromScaled (3278905373173977/250000000000000000:ℚ) (16980615896,17144375882), powerIntervalFromScaled (30307009550265531/500000000000000000:ℚ) (161553027485,162559048256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17299636716728,17344420706058), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17557277938073,17603956395396)⟩,⟨powerIntervalFromScaled (70277902664734469/500000000000000000:ℚ) (557045498310,559471278612), powerIntervalFromScaled (48983105639576023/250000000000000000:ℚ) (908226541832,911510869837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20703606296085,20774796745020), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20986804081021,21060317921919)⟩,⟨powerIntervalFromScaled (240476381632584469/500000000000000000:ℚ) (3405263611826,3410788076808), powerIntervalFromScaled (135392143802651023/250000000000000000:ℚ) (4055256173432,4060767555715)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15481526087476,15513475954886), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2227802313579279/25000000000000000:ℚ) (284854928030,286384263255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17557277938073,17603956395396), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18078601017676,18129167514531)⟩,⟨powerIntervalFromScaled (2961577312913221/25000000000000000:ℚ) (433105746423,435156563173), powerIntervalFromScaled (225449612761310783/1000000000000000000:ℚ) (1116565386281,1120254924299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20986804081021,21060317921919), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21559301468940,21637567411458)⟩,⟨powerIntervalFromScaled (11535392670283221/25000000000000000:ℚ) (3203652341961,3209144429655), powerIntervalFromScaled (576289602454010783/1000000000000000000:ℚ) (4443605477652,4449032366600)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16268759421224,16306148451976)⟩,⟨powerIntervalFromScaled (2372042847628051/500000000000000000:ℚ) (3801876945,3847196079), powerIntervalFromScaled (50182459231425337/500000000000000000:ℚ) (339336064844,341068067941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18078601017676,18129167514531), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18607989385731,18662577183829)⟩,⟨powerIntervalFromScaled (60119373504624663/500000000000000000:ℚ) (442693495448,444775056979), powerIntervalFromScaled (115449393745021949/500000000000000000:ℚ) (1156508547314,1160268704417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21559301468940,21637567411458), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22139944933601,22223104454895)⟩,⟨powerIntervalFromScaled (234154396067824663/500000000000000000:ℚ) (3274334351157,3279839904053), powerIntervalFromScaled (293475757298321949/500000000000000000:ℚ) (4565121440084,4570511182113)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16268759421224,16306148451976), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306)⟩,⟨powerIntervalFromScaled (14740199611530871/1000000000000000000:ℚ) (20164611427,20353813443), powerIntervalFromScaled (28403814675573721/250000000000000000:ℚ) (407275154612,409241525954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18607989385731,18662577183829), powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672)⟩,⟨powerIntervalFromScaled (30076934437101279/250000000000000000:ℚ) (443067370934,445150124968), powerIntervalFromScaled (234644714725069129/1000000000000000000:ℚ) (1184226369652,1188034304869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22139944933601,22223104454895), powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493)⟩,⟨powerIntervalFromScaled (118375823133851279/250000000000000000:ℚ) (3327924588119,3333438816850), powerIntervalFromScaled (595918979007169129/1000000000000000000:ℚ) (4668135479248,4673489913998)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46702411651868507/250000000000000000:ℚ) (846680822212,849832316627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672), powerIntervalFromScaled (527069327/377904000:ℚ) (20244677318429,20312141881392)⟩,⟨powerIntervalFromScaled (15181032490206493/250000000000000000:ℚ) (161985120135,162993176512), powerIntervalFromScaled (146241686569044931/500000000000000000:ℚ) (1637804718302,1642269627252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23930873759575,24029575355956)⟩,⟨powerIntervalFromScaled (104763295217156493/250000000000000000:ℚ) (2780316316115,2785676691654), powerIntervalFromScaled (332113360297244931/500000000000000000:ℚ) (5476502578182,5481466760983)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011)⟩,⟨powerIntervalFromScaled (14337035824140637/1000000000000000000:ℚ) (19358189361,19541024884), powerIntervalFromScaled (228517491384455777/1000000000000000000:ℚ) (1138997998580,1142727457538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20244677318429,20312141881392), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21376366732128,21453106243107)⟩,⟨powerIntervalFromScaled (47114545811144223/1000000000000000000:ℚ) (111502532133,112259496006), powerIntervalFromScaled (292995301885459363/1000000000000000000:ℚ) (1642025261718,1646495300138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23930873759575,24029575355956), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25165778021406,25275571053732)⟩,⟨powerIntervalFromScaled (415734189925744223/1000000000000000000:ℚ) (2747969114146,2753315609228), powerIntervalFromScaled (675241782947959363/1000000000000000000:ℚ) (5610681103912,5615562372215)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (211323200329062769/500000000000000000:ℚ) (2815472656191,2820847475340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21376366732128,21453106243107), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23737548848999,23834541142206)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (203617369054792781/500000000000000000:ℚ) (2665688225815,2670996814028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25165778021406,25275571053732), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (130598901070187231/500000000000000000:ℚ) (1386612592872,1390741093541), powerIntervalFromScaled (405293387965992781/500000000000000000:ℚ) (7341425859998,7344840766213)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T15Pack4Fast.wy smallRowParametersB2T15Pack4Fast.wz smallRowParametersB2T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8093401273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7792657273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-60917/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7574851273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5524659273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-230639/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7864020273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4596196273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-14309/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8570405273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3226429273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-4637/62500:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB2T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB2T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB2T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB2T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
