-- Prove2me | solution 1 for Hlawka310.small_row_band_4_packet_19_20_21_22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:45:56.686897+00:00
-- url     : https://prove2.me/submissions/d3f76808-5a5b-4ad7-9c23-c77b3abff1f7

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

def smallRowParametersB4T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8673786273129/8000000000000:ℚ),(5324482273129/8000000000000:ℚ),(-70623/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (530837448185859753/500000000000000000:ℚ) (10916430163106,10917850215919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1005321169873,1016120634213), powerIntervalFromScaled (379754819/3212184000:ℚ) (101463815593,103653545380)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487609639938009753/500000000000000000:ℚ) (9638509625880,9639035305194)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754), powerIntervalFromScaled (1530954473/12848736000:ℚ) (103185582641,105404220800)⟩,⟨powerIntervalFromScaled (430649754427486957/500000000000000000:ℚ) (8032531247081,8035138410213), powerIntervalFromScaled (247699672664136227/250000000000000000:ℚ) (9865280859269,9865479065344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871), powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596)⟩,⟨powerIntervalFromScaled (403965306437686957/500000000000000000:ℚ) (7312921582295,7316312268848), powerIntervalFromScaled (241771722064061227/250000000000000000:ℚ) (9520805004966,9521497558203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (101463815593,103653545380), powerIntervalFromScaled (3002232961/12848736000:ℚ) (438990945886,445420009923)⟩,⟨powerIntervalFromScaled (413648964971336957/500000000000000000:ℚ) (7571574633358,7574695245455), powerIntervalFromScaled (245164568360436227/250000000000000000:ℚ) (9717487787781,9717900303479)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (103185582641,105404220800), powerIntervalFromScaled (1515040877/8565824000:ℚ) (241245203957,245460794805)⟩,⟨powerIntervalFromScaled (60306834879386841/62500000000000000:ℚ) (9489366664906,9490103426230), powerIntervalFromScaled (1024876650635200251/1000000000000000000:ℚ) (10366571161255,10367124816835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596), powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779)⟩,⟨powerIntervalFromScaled (56119968404549341/62500000000000000:ℚ) (8538581311639,8540579786265), powerIntervalFromScaled (972101986686400251/1000000000000000000:ℚ) (9593336881596,9593926856711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (438990945886,445420009923), powerIntervalFromScaled (7487679607/25697472000:ℚ) (705638438998,714393775741)⟩,⟨powerIntervalFromScaled (57376003748536841/62500000000000000:ℚ) (8820447028910,8822087052074), powerIntervalFromScaled (991296114310700251/1000000000000000000:ℚ) (9872548898675,9872736480729)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (241245203957,245460794805), powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984)⟩,⟨powerIntervalFromScaled (247297818864325363/250000000000000000:ℚ) (9841805984923,9842038451153), powerIntervalFromScaled (1046317423051550551/1000000000000000000:ℚ) (10685854369781,10686905977955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296)⟩,⟨powerIntervalFromScaled (227404530156525363/250000000000000000:ℚ) (8702306701473,8704098611927), powerIntervalFromScaled (979923039855350551/1000000000000000000:ℚ) (9706799665186,9707227551048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (705638438998,714393775741), powerIntervalFromScaled (747574441/2141456000:ℚ) (1040716336679,1051726747608)⟩,⟨powerIntervalFromScaled (232235099748725363/250000000000000000:ℚ) (8974885199332,8976323143368), powerIntervalFromScaled (999878099547450551/1000000000000000000:ℚ) (9998211418134,9998214067259)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984), powerIntervalFromScaled (7511550001/25697472000:ℚ) (710483826525,719276389185)⟩,⟨powerIntervalFromScaled (498857575719948207/500000000000000000:ℚ) (9966492556511,9966542106694), powerIntervalFromScaled (1052572838255497189/1000000000000000000:ℚ) (10779583975481,10780784474445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261)⟩,⟨powerIntervalFromScaled (453373872566148207/500000000000000000:ℚ) (8662043400896,8663886535420), powerIntervalFromScaled (973559245283797189/1000000000000000000:ℚ) (9614445626489,9615005595927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1040716336679,1051726747608), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1446114089802,1459179071787)⟩,⟨powerIntervalFromScaled (461862441589848207/500000000000000000:ℚ) (8901046583960,8902581638965), powerIntervalFromScaled (992776371205997189/1000000000000000000:ℚ) (9894187556134,9894343461150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (710483826525,719276389185), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691)⟩,⟨powerIntervalFromScaled (495277453696688609/500000000000000000:ℚ) (9861719475113,9861922884134), powerIntervalFromScaled (521871453992360807/500000000000000000:ℚ) (10647354023728,10648344826888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956)⟩,⟨powerIntervalFromScaled (444747193533438609/500000000000000000:ℚ) (8421284851228,8423428462393), powerIntervalFromScaled (476635850769560807/500000000000000000:ℚ) (9321909426129,9322879054711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1446114089802,1459179071787), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1923469862073,1938274228439)⟩,⟨powerIntervalFromScaled (451249974409288609/500000000000000000:ℚ) (8602567994533,8604486288353), powerIntervalFromScaled (485089940828510807/500000000000000000:ℚ) (9565517331441,9566146746552)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691), powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048)⟩,⟨powerIntervalFromScaled (919862459229471281/1000000000000000000:ℚ) (8846489714887,8848095940244), powerIntervalFromScaled (511511037305412769/500000000000000000:ℚ) (10339098710190,10339610196216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (461187244448512769/500000000000000000:ℚ) (8881960075352,8883520085442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1923469862073,1938274228439), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (467671506896462769/500000000000000000:ℚ) (9065795325498,9067112472911)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3110393001504,3127333988191)⟩,⟨powerIntervalFromScaled (8149566011809/10000000000000:ℚ) (7406423456487,7409718050064), powerIntervalFromScaled (947684856645828719/1000000000000000000:ℚ) (9241856917039,9242936300035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942)⟩,⟨powerIntervalFromScaled (3440432875529/5000000000000:ℚ) (5777971125292,5782667752210), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4579442281033,4596107790298)⟩,⟨powerIntervalFromScaled (3340396104851/5000000000000:ℚ) (5533142724918,5537995503571), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3110393001504,3127333988191), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339)⟩,⟨powerIntervalFromScaled (339831556664439193/500000000000000000:ℚ) (5674482629148,5679247173403), powerIntervalFromScaled (437348954745601793/500000000000000000:ℚ) (8216539947914,8218931087436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942), powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186)⟩,⟨powerIntervalFromScaled (274705088872089193/500000000000000000:ℚ) (4152915575677,4158324926020), powerIntervalFromScaled (373909437566801793/500000000000000000:ℚ) (6528641004714,6532765730340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4579442281033,4596107790298), powerIntervalFromScaled (306420629/377904000:ℚ) (6371086455140,6384459455938)⟩,⟨powerIntervalFromScaled (251071381884489193/500000000000000000:ℚ) (3639375262389,3644828288104), powerIntervalFromScaled (363896490769151793/500000000000000000:ℚ) (6273726128745,6278060172777)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6386789021370,6400121703884)⟩,⟨powerIntervalFromScaled (544925886164349449/1000000000000000000:ℚ) (4103275101797,4108692978478), powerIntervalFromScaled (50416509647463159/62500000000000000:ℚ) (7296107833151,7299515612386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014)⟩,⟨powerIntervalFromScaled (418084701451349449/1000000000000000000:ℚ) (2781537798232,2786814910551), powerIntervalFromScaled (42262270653575659/62500000000000000:ℚ) (5632063989854,5636855568153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6371086455140,6384459455938), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8481935524197,8488433455411)⟩,⟨powerIntervalFromScaled (336094711011649449/1000000000000000000:ℚ) (2019212790558,2024003671521), powerIntervalFromScaled (39300994808456909/62500000000000000:ℚ) (5062623623775,5067730818364)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6386789021370,6400121703884), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002)⟩,⟨powerIntervalFromScaled (103477323124688773/250000000000000000:ℚ) (2740872945556,2746132815752), powerIntervalFromScaled (372430583464013043/500000000000000000:ℚ) (6490788399911,6494945152995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (74383211576313773/250000000000000000:ℚ) (1688586045032,1693040847690), powerIntervalFromScaled (308818689797713043/500000000000000000:ℚ) (4931119430561,4936286400949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8481935524197,8488433455411), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621)⟩,⟨powerIntervalFromScaled (43182760309213773/250000000000000000:ℚ) (760328753892,763236172475), powerIntervalFromScaled (267673258322663043/500000000000000000:ℚ) (3997872114526,4003305132569)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10934818814511,10939386178690)⟩,⟨powerIntervalFromScaled (143917082838140247/500000000000000000:ℚ) (1608440945252,1612800473056), powerIntervalFromScaled (690118190960911923/1000000000000000000:ℚ) (5803020050082,5807699823593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885)⟩,⟨powerIntervalFromScaled (94336001228390247/500000000000000000:ℚ) (865471956785,868614764497), powerIntervalFromScaled (573250505298211923/1000000000000000000:ℚ) (4419990035221,4425338685038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13666446188270,13686408563498)⟩,⟨powerIntervalFromScaled (6565963597740247/500000000000000000:ℚ) (17339744858,17503802489), powerIntervalFromScaled (448743405627111923/1000000000000000000:ℚ) (3085889422191,3091268448787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10934818814511,10939386178690), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061)⟩,⟨powerIntervalFromScaled (167203493717143823/1000000000000000000:ℚ) (724896301812,727719670484), powerIntervalFromScaled (128698720952786453/200000000000000000:ℚ) (5236955992342,5241976167883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885), powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084)⟩,⟨powerIntervalFromScaled (93302607214843823/1000000000000000000:ℚ) (307989373806,309581220050), powerIntervalFromScaled (108970812817486453/200000000000000000:ℚ) (4102481589511,4107899595292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13666446188270,13686408563498), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (74066173477606453/200000000000000000:ℚ) (2328072031706,2333103781894)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376)⟩,⟨powerIntervalFromScaled (1069565756005343/20000000000000000:ℚ) (136103067019,136972108933), powerIntervalFromScaled (75761707048539407/125000000000000000:ℚ) (4796481723017,4801704512193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800)⟩,⟨powerIntervalFromScaled (251538369157343/20000000000000000:ℚ) (16275143520,16430670617), powerIntervalFromScaled (66581677107339407/125000000000000000:ℚ) (3968397303904,3973833824274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20171135868042,20237381945582)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37502382385126907/125000000000000000:ℚ) (1709329842702,1713808375092)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18446149296905,18499000726179)⟩,⟨powerIntervalFromScaled (62028110289388029/500000000000000000:ℚ) (467816796429,469943640410), powerIntervalFromScaled (216111596451251539/500000000000000000:ℚ) (2920641097780,2925970606109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147)⟩,⟨powerIntervalFromScaled (51304105440988029/500000000000000000:ℚ) (354093278525,355849876847), powerIntervalFromScaled (195806327341501539/500000000000000000:ℚ) (2526986063951,2532140202664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20171135868042,20237381945582), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22008744895573,22090024066482)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (117523056725761971/500000000000000000:ℚ) (1194811436313,1198577531813)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18446149296905,18499000726179), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (205382535154862769/500000000000000000:ℚ) (2710377127446,2715623481301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (194739191129312769/500000000000000000:ℚ) (2506804354142,2511947165070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22008744895573,22090024066482), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23931929748649,24029716287688)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3671206153615387/12500000000000000:ℚ) (1656736041489,1661153672325)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3036019516667,3052899057459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6670997416106657/20000000000000000:ℚ) (1996819043455,2001589856864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (120138137/321218400:ℚ) (1206960420652,1218889185756)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1005321169873,1016120634213), powerIntervalFromScaled (49037531/100380750:ℚ) (2143325065211,2158734644040)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8392453661496657/20000000000000000:ℚ) (2796564393219,2801847653286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3036019516667,3052899057459), powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141)⟩,⟨powerIntervalFromScaled (13067563514173547/200000000000000000:ℚ) (182601034360,183686992096), powerIntervalFromScaled (285002632394009753/500000000000000000:ℚ) (4383323978167,4388682410147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1206960420652,1218889185756), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (54534906701433547/200000000000000000:ℚ) (1485686209951,1489888216163), powerIntervalFromScaled (376455587194759753/500000000000000000:ℚ) (6593975982107,6598044664078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2143325065211,2158734644040), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (28383677058993547/200000000000000000:ℚ) (569895260231,572318834738), powerIntervalFromScaled (329637354966809753/500000000000000000:ℚ) (5426477576681,5431393411627)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4932578284603,4948818765720)⟩,⟨powerIntervalFromScaled (188479027181486957/500000000000000000:ℚ) (2389456423371,2394528533957), powerIntervalFromScaled (485621903757436511/1000000000000000000:ℚ) (3465043350708,3470487499627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (713423611/1284873600:ℚ) (2822586148060,2839241505731)⟩,⟨powerIntervalFromScaled (293957890180936957/500000000000000000:ℚ) (4586891245342,4592189730816), powerIntervalFromScaled (692891897776536511/1000000000000000000:ℚ) (5837274292832,5841930760467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4223965336600,4240930752193)⟩,⟨powerIntervalFromScaled (223873427857836957/500000000000000000:ℚ) (3075839291238,3081215687962), powerIntervalFromScaled (562244078837936511/1000000000000000000:ℚ) (4296030565352,4301410451389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4932578284603,4948818765720), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884)⟩,⟨powerIntervalFromScaled (198381957117075717/500000000000000000:ℚ) (2575908158142,2581088768641), powerIntervalFromScaled (124386706635186227/250000000000000000:ℚ) (3590604633553,3596056448314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2822586148060,2839241505731), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515)⟩,⟨powerIntervalFromScaled (305181265185525717/500000000000000000:ℚ) (4846132433959,4851335281770), powerIntervalFromScaled (177136510048761227/250000000000000000:ℚ) (6031795585747,6036314113472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4223965336600,4240930752193), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4730806252383,4747304528572)⟩,⟨powerIntervalFromScaled (230351138382675717/500000000000000000:ℚ) (3207304194366,3212711205584), powerIntervalFromScaled (142102030335261227/250000000000000000:ℚ) (4365314548928,4370677619559)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346)⟩,⟨powerIntervalFromScaled (25313559732255591/62500000000000000:ℚ) (2654907956284,2660128417452), powerIntervalFromScaled (498081386814200251/1000000000000000000:ℚ) (3596266441927,3601718447362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347)⟩,⟨powerIntervalFromScaled (38766315325999341/62500000000000000:ℚ) (4961885131102,4967038577063), powerIntervalFromScaled (711827479702700251/1000000000000000000:ℚ) (6072828098366,6077316332743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4730806252383,4747304528572), powerIntervalFromScaled (190739977/256974720:ℚ) (5268480142354,5284207148332)⟩,⟨powerIntervalFromScaled (28814670169843091/62500000000000000:ℚ) (3210700681112,3216108376041), powerIntervalFromScaled (562114583661000251/1000000000000000000:ℚ) (4294578826271,4299959047042)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6066582865276,6080701664711)⟩,⟨powerIntervalFromScaled (106510726821150363/250000000000000000:ℚ) (2859569752293,2864877494197), powerIntervalFromScaled (235485243110162091/500000000000000000:ℚ) (3312737369421,3318163147230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347), powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607)⟩,⟨powerIntervalFromScaled (160432986523750363/250000000000000000:ℚ) (5215933010547,5220964141180), powerIntervalFromScaled (343232314622562091/500000000000000000:ℚ) (5757998039849,5762707989896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5268480142354,5284207148332), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5548952493816,5564174261246)⟩,⟨powerIntervalFromScaled (119423911907775363/250000000000000000:ℚ) (3382376731634,3387812168532), powerIntervalFromScaled (263547975722262091/500000000000000000:ℚ) (3907793329499,3913236029666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6066582865276,6080701664711), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144)⟩,⟨powerIntervalFromScaled (420801045985111359/1000000000000000000:ℚ) (2808094823548,2813382719835), powerIntervalFromScaled (463783656919650551/1000000000000000000:ℚ) (3238829426834,3244242579995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (636680885713511359/1000000000000000000:ℚ) (5155805080985,5160866850091), powerIntervalFromScaled (679772403832150551/1000000000000000000:ℚ) (5675821526204,5680585209500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5548952493816,5564174261246), powerIntervalFromScaled (1557/2000:ℚ) (5837219523190,5851853433469)⟩,⟨powerIntervalFromScaled (467817187052611359/1000000000000000000:ℚ) (3280244082661,3285664614274), powerIntervalFromScaled (515546694065650551/1000000000000000000:ℚ) (3782803686741,3788254711266)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265)⟩,⟨powerIntervalFromScaled (206404540465948207/500000000000000000:ℚ) (2730189634382,2735444827035), powerIntervalFromScaled (18155213877680969/40000000000000000:ℚ) (3137860346217,3143252201998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258)⟩,⟨powerIntervalFromScaled (314311960216298207/500000000000000000:ℚ) (5060355690239,5065463958968), powerIntervalFromScaled (26804331153544969/40000000000000000:ℚ) (5557818006829,5562655762708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5837219523190,5851853433469), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6133308823083,6147270142157)⟩,⟨powerIntervalFromScaled (227457888071348207/500000000000000000:ℚ) (3148369308759,3153763603006), powerIntervalFromScaled (20040267345732969/40000000000000000:ℚ) (3627300051048,3632752867624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765)⟩,⟨powerIntervalFromScaled (201051307709616341/500000000000000000:ℚ) (2626924541739,2632131290847), powerIntervalFromScaled (441303137873697189/1000000000000000000:ℚ) (3011107600346,3016465885468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701)⟩,⟨powerIntervalFromScaled (308797524562816341/500000000000000000:ℚ) (4930623553569,4935790739620), powerIntervalFromScaled (657513051505297189/1000000000000000000:ℚ) (5405214905542,5410142941048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6133308823083,6147270142157), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6437247445290,6450449359296)⟩,⟨powerIntervalFromScaled (219512887583066341/500000000000000000:ℚ) (2988334985648,2993686411077), powerIntervalFromScaled (483517122565597189/1000000000000000000:ℚ) (3443029659102,3448471776385)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147)⟩,⟨powerIntervalFromScaled (181289548623888609/500000000000000000:ℚ) (2256920202746,2261902163739), powerIntervalFromScaled (217020955545010807/500000000000000000:ℚ) (2938691124619,2944026702072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701), powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886)⟩,⟨powerIntervalFromScaled (288324155386938609/500000000000000000:ℚ) (4458483909807,4463821805214), powerIntervalFromScaled (324987435240810807/500000000000000000:ℚ) (5314532350214,5319511023341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6437247445290,6450449359296), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7068778293673,7080192806791)⟩,⟨powerIntervalFromScaled (194154045491688609/500000000000000000:ℚ) (2495759963501,2500896473500), powerIntervalFromScaled (235533273054110807/500000000000000000:ℚ) (3313728822029,3319154752465)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7866732598826,7875516856893)⟩,⟨powerIntervalFromScaled (326968575644971281/1000000000000000000:ℚ) (1939276199625,1943993729721), powerIntervalFromScaled (392096214248128511/1000000000000000000:ℚ) (2531565766084,2536722442013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5744704784650,5759534719541)⟩,⟨powerIntervalFromScaled (538566789380171281/1000000000000000000:ℚ) (4033207655546,4038636050864), powerIntervalFromScaled (606691767560028511/1000000000000000000:ℚ) (4803428461499,4808648506245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7068778293673,7080192806791), powerIntervalFromScaled (1899994559/2141456000:ℚ) (7732018489003,7741274220825)⟩,⟨powerIntervalFromScaled (340392839251771281/1000000000000000000:ℚ) (2057214965042,2062039060168), powerIntervalFromScaled (417905928687728511/1000000000000000000:ℚ) (2779792801877,2785069192491)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7866732598826,7875516856893), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (4395536461302263/15625000000000000:ℚ) (1555266723765,1559559788099), powerIntervalFromScaled (170508370058812769/500000000000000000:ℚ) (2062749952057,2067578797508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5744704784650,5759534719541), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (15293200762863901/31250000000000000:ℚ) (3504485287574,3509932559292), powerIntervalFromScaled (276609760767612769/500000000000000000:ℚ) (4195233519990,4200634907419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/2141456000:ℚ) (7732018489003,7741274220825), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (4395536461302263/15625000000000000:ℚ) (1555266723765,1559559788099), powerIntervalFromScaled (177244075549962769/500000000000000000:ℚ) (2183409717596,2188336744839)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9610161729941,9611939284379)⟩,⟨powerIntervalFromScaled (1664960715621/10000000000000:ℚ) (720400623586,723213146699), powerIntervalFromScaled (298143028178828719/1000000000000000000:ℚ) (1693669645685,1698130298475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728)⟩,⟨powerIntervalFromScaled (56919363973/156250000000:ℚ) (2272508095233,2277501244850), powerIntervalFromScaled (506885404686828719/1000000000000000000:ℚ) (3689921806235,3695375065497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9913952376021,9914350878674)⟩,⟨powerIntervalFromScaled (681274560663/5000000000000:ℚ) (536838723835,539169441102), powerIntervalFromScaled (298143028178828719/1000000000000000000:ℚ) (1693669645685,1698130298475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9610161729941,9611939284379), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (26463297255239193/500000000000000000:ℚ) (134047867413,134906827031), powerIntervalFromScaled (112360518323751793/500000000000000000:ℚ) (1118596638286,1122232065496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728), powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895)⟩,⟨powerIntervalFromScaled (118249858986639193/500000000000000000:ℚ) (1205669061012,1209453173540), powerIntervalFromScaled (211646791781701793/500000000000000000:ℚ) (2832534336405,2837831827869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9913952376021,9914350878674), powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (97170986019751793/500000000000000000:ℚ) (903901472296,907125450932)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11167966632031909/62500000000000000:ℚ) (799107759006,802104359082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717)⟩,⟨powerIntervalFromScaled (127153032881049449/1000000000000000000:ℚ) (485051452326,487230539437), powerIntervalFromScaled (22641339880781909/62500000000000000:ℚ) (2254019509727,2258999371091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13260982838526,13278484064806)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (142910349927850551/1000000000000000000:ℚ) (575749577295,578189295092)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176), powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49181674521774283/500000000000000000:ℚ) (332808695970,334490418898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124)⟩,⟨powerIntervalFromScaled (31211514121638773/250000000000000000:ℚ) (472193577714,474333776976), powerIntervalFromScaled (131219299062774283/500000000000000000:ℚ) (1404576281325,1408666021453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13260982838526,13278484064806), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14178896119563,14202049766019)⟩,⟨powerIntervalFromScaled (3075506737575717/500000000000000000:ℚ) (5698285327,5761688632), powerIntervalFromScaled (38907407900736227/250000000000000000:ℚ) (652477172141,655120608118)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45824443669313043/500000000000000000:ℚ) (300012883824,301575224929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (93412502623063489/1000000000000000000:ℚ) (308521796856,310115601516), powerIntervalFromScaled (122251950131163043/500000000000000000:ℚ) (1266012606280,1269894243880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14178896119563,14202049766019), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (17174771445636957/500000000000000000:ℚ) (71084003381,71606750774), powerIntervalFromScaled (197526208825536511/1000000000000000000:ℚ) (925715221869,928984189691)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54684647019640993/1000000000000000000:ℚ) (140631592901,141522688564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124)⟩,⟨powerIntervalFromScaled (56487440666440247/500000000000000000:ℚ) (407802673390,409739993369), powerIntervalFromScaled (195186117746740993/1000000000000000000:ℚ) (909668180358,912904127604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15617300079746,15649867174006)⟩,⟨powerIntervalFromScaled (93977811721259007/1000000000000000000:ℚ) (311265238195,312869112475), powerIntervalFromScaled (91606966927659753/500000000000000000:ℚ) (828984830838,832048227155)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55592993306523541/1000000000000000000:ℚ) (144072414145,144980120970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124), powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254)⟩,⟨powerIntervalFromScaled (51838164696670707/500000000000000000:ℚ) (359514834412,361290196215), powerIntervalFromScaled (189490281992223541/1000000000000000000:ℚ) (870985142580,874139748308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15617300079746,15649867174006), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16113246694319,16149206999540)⟩,⟨powerIntervalFromScaled (104845988596676459/1000000000000000000:ℚ) (365481798322,367277670798), powerIntervalFromScaled (98887383117629293/500000000000000000:ℚ) (927424933651,930697395142)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14577703089793,14603400732439)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30360993924219/800000000000000:ℚ) (82283529615,82870675837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13343162037999,13361157436874)⟩,⟨powerIntervalFromScaled (118879649783803571/1000000000000000000:ℚ) (439455362062,441494163639), powerIntervalFromScaled (131966520771739/800000000000000:ℚ) (710657907744,713446783816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16113246694319,16149206999540), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16364319322094,16402024963356)⟩,⟨powerIntervalFromScaled (107649325247141/800000000000000:ℚ) (527078395448,529381125431), powerIntervalFromScaled (185207102864396429/1000000000000000000:ℚ) (842251089376,845343629107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14577703089793,14603400732439), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (154272467372379/3906250000000000:ℚ) (87236962615,87851847332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13343162037999,13361157436874), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559)⟩,⟨powerIntervalFromScaled (28971593440345607/250000000000000000:ℚ) (423315648991,425303144423), powerIntervalFromScaled (2546060262917641/15625000000000000:ℚ) (697986605734,700744429507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16364319322094,16402024963356), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16617460956920,16656944667977)⟩,⟨powerIntervalFromScaled (4348995986961593/31250000000000000:ℚ) (553762519347,556141142703), powerIntervalFromScaled (47709755320104393/250000000000000000:ℚ) (880096611945,883270602488)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14960842847335,14989032894907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8305676033151431/200000000000000000:ℚ) (93909993409,94561587625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13799515825096,13820298338303)⟩,⟨powerIntervalFromScaled (22662532293887399/200000000000000000:ℚ) (409592954683,411536109323), powerIntervalFromScaled (32271557510631431/200000000000000000:ℚ) (688015637479,690748786544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16617460956920,16656944667977), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16872673677657,16913968376074)⟩,⟨powerIntervalFromScaled (28671321200148569/200000000000000000:ℚ) (578389471505,580836439837), powerIntervalFromScaled (39210868461532601/200000000000000000:ℚ) (915611550667,918859776401)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14960842847335,14989032894907), powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (44057290292311923/1000000000000000000:ℚ) (102419165414,103116551199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13799515825096,13820298338303), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778)⟩,⟨powerIntervalFromScaled (55580391328832691/500000000000000000:ℚ) (398230560108,400136484404), powerIntervalFromScaled (160189992516211923/1000000000000000000:ℚ) (680721819264,683436782922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16872673677657,16913968376074), powerIntervalFromScaled (826156537/642436800:ℚ) (17129959550428,17173098336612)⟩,⟨powerIntervalFromScaled (147125792739888077/1000000000000000000:ℚ) (600839334008,603347246310), powerIntervalFromScaled (100425388712867309/500000000000000000:ℚ) (948666311270,951981790543)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15349282067223,15380046107043)⟩,⟨powerIntervalFromScaled (202975418943823/1000000000000000000:ℚ) (38190005,38902302), powerIntervalFromScaled (9416519062107551/200000000000000000:ℚ) (112902016806,113654375242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14264053841260,14287746330556)⟩,⟨powerIntervalFromScaled (109432953067643823/1000000000000000000:ℚ) (389181253706,391057182758), powerIntervalFromScaled (31889294594667551/200000000000000000:ℚ) (676090860290,678794217595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17129959550428,17173098336612), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17389320628783,17434336785033)⟩,⟨powerIntervalFromScaled (30094682617472449/200000000000000000:ℚ) (621005117857,623566709869), powerIntervalFromScaled (205226092380056177/1000000000000000000:ℚ) (979142562266,982518532525)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15349282067223,15380046107043), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15545491758556,15577573634575)⟩,⟨powerIntervalFromScaled (2833126297618409/1000000000000000000:ℚ) (1826989276,1850432926), powerIntervalFromScaled (25303180866314603/500000000000000000:ℚ) (125514380594,126330966976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14264053841260,14287746330556), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351)⟩,⟨powerIntervalFromScaled (108131337020018409/1000000000000000000:ℚ) (382408092632,384261366814), powerIntervalFromScaled (79564592164464603/500000000000000000:ℚ) (674117717507,676816115326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17389320628783,17434336785033), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17650758953862,17697685943425)⟩,⟨powerIntervalFromScaled (76698747211685397/500000000000000000:ℚ) (638792063505,641400194563), powerIntervalFromScaled (209178104587381591/1000000000000000000:ℚ) (1006932688991,1010362590156)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15545491758556,15577573634575), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15743029643686,15776450045668)⟩,⟨powerIntervalFromScaled (1491279194211261/250000000000000000:ℚ) (5447391049,5508370111), powerIntervalFromScaled (213400825861399/3906250000000000:ℚ) (140427741813,141317849448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14736793833510,14763520715231)⟩,⟨powerIntervalFromScaled (26814512455136261/250000000000000000:ℚ) (377885088123,379723134664), powerIntervalFromScaled (4976251195013067/31250000000000000:ℚ) (674806882922,677507013928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17650758953862,17697685943425), powerIntervalFromScaled (33744874669/25697472000:ℚ) (17914276554562,17963148020701)⟩,⟨powerIntervalFromScaled (2435876689220029/15625000000000000:ℚ) (654117087713,656764725574), powerIntervalFromScaled (53176170181613739/250000000000000000:ℚ) (1031939346244,1035416802600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15743029643686,15776450045668), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715)⟩,⟨powerIntervalFromScaled (9601133309603591/1000000000000000000:ℚ) (10951725413,11062871009), powerIntervalFromScaled (7394665445303673/125000000000000000:ℚ) (157826789188,158799703740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14736793833510,14763520715231), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849)⟩,⟨powerIntervalFromScaled (106815159996203591/1000000000000000000:ℚ) (375597794432,377428109746), powerIntervalFromScaled (19972613072503673/125000000000000000:ℚ) (678172598132,680881178606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (17914276554562,17963148020701), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18179875447689,18230725212764)⟩,⟨powerIntervalFromScaled (19745920940646327/125000000000000000:ℚ) (666908352917,669588556922), powerIntervalFromScaled (215803734495296409/1000000000000000000:ℚ) (1054075094734,1057593895544)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16142094380340,16178254290153)⟩,⟨powerIntervalFromScaled (2748663346527973/200000000000000000:ℚ) (18537061059,18710596271), powerIntervalFromScaled (64188436519211513/1000000000000000000:ℚ) (177907238530,178972185058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15217753316058,15247640543650)⟩,⟨powerIntervalFromScaled (21360938276587973/200000000000000000:ℚ) (375543783058,377373915560), powerIntervalFromScaled (160753613266811513/1000000000000000000:ℚ) (684238992740,686962740048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18179875447689,18230725212764), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18447557638114,18500419702674)⟩,⟨powerIntervalFromScaled (159609426224788487/1000000000000000000:ℚ) (677104941474,679810844339), powerIntervalFromScaled (43694644903892027/200000000000000000:ℚ) (1073262109855,1076816188886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16142094380340,16178254290153), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16343623410578,16381184494523)⟩,⟨powerIntervalFromScaled (18393764229863449/1000000000000000000:ℚ) (28429487704,28677459106), powerIntervalFromScaled (69725849552285803/1000000000000000000:ℚ) (200873956796,202040041545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15217753316058,15247640543650), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086)⟩,⟨powerIntervalFromScaled (107228625073563449/1000000000000000000:ℚ) (377732987627,379570520697), powerIntervalFromScaled (162159955980485803/1000000000000000000:ℚ) (693040145328,695785754945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18447557638114,18500419702674), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18717325118926,18772233660809)⟩,⟨powerIntervalFromScaled (160820476225114197/1000000000000000000:ℚ) (684656621827,687381410320), powerIntervalFromScaled (220711152398736551/1000000000000000000:ℚ) (1089431953971,1093015368064)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16343623410578,16381184494523), powerIntervalFromScaled (130061674567/102789888000:ℚ) (16546484992159,16585468324537)⟩,⟨powerIntervalFromScaled (23554531168856999/1000000000000000000:ℚ) (40865949814,41200244823), powerIntervalFromScaled (37885712220227983/500000000000000000:ℚ) (226939382275,228215531044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15706949576816,15740124623819)⟩,⟨powerIntervalFromScaled (108088901240656999/1000000000000000000:ℚ) (382187909659,384040444397), powerIntervalFromScaled (82000843882427983/500000000000000000:ℚ) (704620067789,707394189741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18717325118926,18772233660809), powerIntervalFromScaled (11558786307/8565824000:ℚ) (18989179871583,19046169245026)⟩,⟨powerIntervalFromScaled (80799373197172017/500000000000000000:ℚ) (689523697341,692260592030), powerIntervalFromScaled (222515560880043001/1000000000000000000:ℚ) (1102525405424,1106132312231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (130061674567/102789888000:ℚ) (16546484992159,16585468324537), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137)⟩,⟨powerIntervalFromScaled (29227632822033479/1000000000000000000:ℚ) (56088623808,56520928890), powerIntervalFromScaled (16465397399826453/200000000000000000:ℚ) (256322216614,257717111204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15706949576816,15740124623819), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925)⟩,⟨powerIntervalFromScaled (109387420843233479/1000000000000000000:ℚ) (388943681127,390818818529), powerIntervalFromScaled (33256105706686453/200000000000000000:ℚ) (719032615915,721841830535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (18989179871583,19046169245026), powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817)⟩,⟨powerIntervalFromScaled (32388500188653547/200000000000000000:ℚ) (691676931456,694419165728), powerIntervalFromScaled (223884532145966521/1000000000000000000:ℚ) (1112492339160,1116116974155)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17163075776839,17206453249399)⟩,⟨powerIntervalFromScaled (291597499959343/20000000000000000:ℚ) (20215981374,20402613420), powerIntervalFromScaled (117528197690183207/1000000000000000000:ℚ) (432144537561,434160210046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806)⟩,⟨powerIntervalFromScaled (1715355443145343/20000000000000000:ℚ) (272193318705,273650229905), powerIntervalFromScaled (197132033666283207/1000000000000000000:ℚ) (923005933744,926269355733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817), powerIntervalFromScaled (1179165737/856582400:ℚ) (19817287403710,19880727148175)⟩,⟨powerIntervalFromScaled (133716168823116793/1000000000000000000:ℚ) (522226199547,524514916475), powerIntervalFromScaled (5056950297592657/20000000000000000:ℚ) (1329905230067,1333885480093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17163075776839,17206453249399), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790)⟩,⟨powerIntervalFromScaled (28233589695041069/1000000000000000000:ℚ) (53312005943,53726950570), powerIntervalFromScaled (67252349161624693/500000000000000000:ℚ) (526751067313,529052854072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806), powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993)⟩,⟨powerIntervalFromScaled (90151880574741069/1000000000000000000:ℚ) (292850016914,294385593996), powerIntervalFromScaled (102594877788424693/500000000000000000:ℚ) (978888196901,982263668169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19817287403710,19880727148175), powerIntervalFromScaled (527069327/377904000:ℚ) (20379831267258,20447746225253)⟩,⟨powerIntervalFromScaled (65458232181925307/500000000000000000:ℚ) (506261343015,508503477608), powerIntervalFromScaled (253817768451258931/1000000000000000000:ℚ) (1337399892288,1341391406903)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18003917209530,18053454300320)⟩,⟨powerIntervalFromScaled (43966917234463693/1000000000000000000:ℚ) (102111052407,102806799022), powerIntervalFromScaled (38389022483767807/250000000000000000:ℚ) (639761351626,642371997477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581)⟩,⟨powerIntervalFromScaled (96317002308363693/1000000000000000000:ℚ) (322699132158,324344590206), powerIntervalFromScaled (53757298091117807/250000000000000000:ℚ) (1048528723399,1052037230215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20379831267258,20447746225253), powerIntervalFromScaled (18153228181/12848736000:ℚ) (20950770817124,21023302566081)⟩,⟨powerIntervalFromScaled (31586293199557193/250000000000000000:ℚ) (480536354000,482701843863), powerIntervalFromScaled (253017909341636307/1000000000000000000:ℚ) (1331220460116,1335202691475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18003917209530,18053454300320), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338)⟩,⟨powerIntervalFromScaled (30897217444957593/500000000000000000:ℚ) (168256725498,169277888194), powerIntervalFromScaled (21836919777476907/125000000000000000:ℚ) (773049382166,775986371366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249)⟩,⟨powerIntervalFromScaled (52138421699407593/500000000000000000:ℚ) (362574422465,364360319445), powerIntervalFromScaled (28332814666614407/125000000000000000:ℚ) (1132805299698,1136465656413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (20950770817124,21023302566081), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21530121243017,21607412720853)⟩,⟨powerIntervalFromScaled (14998750317448093/125000000000000000:ℚ) (445491084438,447548844766), powerIntervalFromScaled (125217053680792407/500000000000000000:ℚ) (1311321312138,1315273359192)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19305430152906,19364863213496)⟩,⟨powerIntervalFromScaled (18734985923538029/500000000000000000:ℚ) (80757016728,81335526369), powerIntervalFromScaled (133335429516251539/500000000000000000:ℚ) (1437936938552,1442073672906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447)⟩,⟨powerIntervalFromScaled (29657596075988029/500000000000000000:ℚ) (158445167689,159420970774), powerIntervalFromScaled (154418642957901539/500000000000000000:ℚ) (1783551583677,1788111995232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21530121243017,21607412720853), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22714114652274,22801359779701)⟩,⟨powerIntervalFromScaled (21551641410548461/500000000000000000:ℚ) (99181591176,99861683217), powerIntervalFromScaled (153089842386711971/500000000000000000:ℚ) (1761077280776,1765613391769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19305430152906,19364863213496), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (162418492354812769/500000000000000000:ℚ) (1920754083389,1925453927421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (173257218225862769/500000000000000000:ℚ) (2111727344291,2116597271123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22714114652274,22801359779701), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23931929748649,24029716287688)⟩,⟨powerIntervalFromScaled (8015732613587231/500000000000000000:ℚ) (23236764438,23446446945), powerIntervalFromScaled (3671206153615387/12500000000000000:ℚ) (1656736041489,1661153672325)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T19Pack4Fast.wy smallRowParametersB4T19Pack4Fast.wz smallRowParametersB4T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T20Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9266039273129/8000000000000:ℚ),(5779407273129/8000000000000:ℚ),(-246921/500000:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (85987307/1606092000:ℚ) (18476829315,19025707151)⟩,⟨powerIntervalFromScaled (923841465637231/500000000000000000:ℚ) (975776944,989216556), powerIntervalFromScaled (530837448185859753/500000000000000000:ℚ) (10916430163106,10917850215919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (530837448185859753/500000000000000000:ℚ) (10916430163106,10917850215919)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (18476829315,19025707151), powerIntervalFromScaled (477677323/3212184000:ℚ) (166156965067,169353902569)⟩,⟨powerIntervalFromScaled (427452270339036957/500000000000000000:ℚ) (7945174302445,7947881846794), powerIntervalFromScaled (1072344514162350551/1000000000000000000:ℚ) (11077540005696,11079221805194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296)⟩,⟨powerIntervalFromScaled (373672488902686957/500000000000000000:ℚ) (6522571375155,6526701258269), powerIntervalFromScaled (1046724176702450551/1000000000000000000:ℚ) (10691941163814,10693002403972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754), powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984)⟩,⟨powerIntervalFromScaled (413459066318286957/500000000000000000:ℚ) (7566474923890,7569600988726), powerIntervalFromScaled (1070435979102750551/1000000000000000000:ℚ) (11048666376202,11050301008687)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (166156965067,169353902569), powerIntervalFromScaled (1605006583/6424368000:ℚ) (506920409260,514000229311)⟩,⟨powerIntervalFromScaled (509121383713648207/500000000000000000:ℚ) (10268408019675,10268811496468), powerIntervalFromScaled (549087797065260807/500000000000000000:ℚ) (11470672973098,11473007988857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956)⟩,⟨powerIntervalFromScaled (431404902881398207/500000000000000000:ℚ) (8053206663724,8055789862605), powerIntervalFromScaled (495751265523560807/500000000000000000:ℚ) (9875565429722,9875748600051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691)⟩,⟨powerIntervalFromScaled (481935163044648207/500000000000000000:ℚ) (9474377197598,9475134982661), powerIntervalFromScaled (535258062009410807/500000000000000000:ℚ) (11049878382274,11051514992401)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (506920409260,514000229311), powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952)⟩,⟨powerIntervalFromScaled (1008146190239071281/1000000000000000000:ℚ) (10119576938273,10119755383756), powerIntervalFromScaled (538498979537112769/500000000000000000:ℚ) (11148040699173,11149838135575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (461187244448512769/500000000000000000:ℚ) (8881960075352,8883520085442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691), powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048)⟩,⟨powerIntervalFromScaled (919862459229471281/1000000000000000000:ℚ) (8846489714887,8848095940244), powerIntervalFromScaled (511511037305412769/500000000000000000:ℚ) (10339098710190,10339610196216)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB4T20Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1814291855172,1828752886531)⟩,⟨powerIntervalFromScaled (9448147113469/10000000000000:ℚ) (9200816905869,9201952158802), powerIntervalFromScaled (1035593698962428719/1000000000000000000:ℚ) (10525778731292,10526578887538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942)⟩,⟨powerIntervalFromScaled (3440432875529/5000000000000:ℚ) (5777971125292,5782667752210), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3110393001504,3127333988191)⟩,⟨powerIntervalFromScaled (8149566011809/10000000000000:ℚ) (7406423456487,7409718050064), powerIntervalFromScaled (947684856645828719/1000000000000000000:ℚ) (9241856917039,9242936300035)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1814291855172,1828752886531), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2800252530477,2816880180877)⟩,⟨powerIntervalFromScaled (429450345637539193/500000000000000000:ℚ) (7999727120250,8002372144003), powerIntervalFromScaled (502154012062201793/500000000000000000:ℚ) (10063180749605,10063274771589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942), powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186)⟩,⟨powerIntervalFromScaled (274705088872089193/500000000000000000:ℚ) (4152915575677,4158324926020), powerIntervalFromScaled (373909437566801793/500000000000000000:ℚ) (6528641004714,6532765730340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3110393001504,3127333988191), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339)⟩,⟨powerIntervalFromScaled (339831556664439193/500000000000000000:ℚ) (5674482629148,5679247173403), powerIntervalFromScaled (437348954745601793/500000000000000000:ℚ) (8216539947914,8218931087436)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2800252530477,2816880180877), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4017480482831,4034556958558)⟩,⟨powerIntervalFromScaled (781482360696949449/1000000000000000000:ℚ) (6964363220088,6968096348512), powerIntervalFromScaled (61618706837600659/62500000000000000:ℚ) (9793785369017,9794087660220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014)⟩,⟨powerIntervalFromScaled (418084701451349449/1000000000000000000:ℚ) (2781537798232,2786814910551), powerIntervalFromScaled (42262270653575659/62500000000000000:ℚ) (5632063989854,5636855568153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6386789021370,6400121703884)⟩,⟨powerIntervalFromScaled (544925886164349449/1000000000000000000:ℚ) (4103275101797,4108692978478), powerIntervalFromScaled (50416509647463159/62500000000000000:ℚ) (7296107833151,7299515612386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4017480482831,4034556958558), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5471897755616,5487265030166)⟩,⟨powerIntervalFromScaled (178962210495588773/250000000000000000:ℚ) (6123233560991,6127684020789), powerIntervalFromScaled (490896010390963043/500000000000000000:ℚ) (9733976461872,9734365231764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (74383211576313773/250000000000000000:ℚ) (1688586045032,1693040847690), powerIntervalFromScaled (308818689797713043/500000000000000000:ℚ) (4931119430561,4936286400949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6386789021370,6400121703884), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002)⟩,⟨powerIntervalFromScaled (103477323124688773/250000000000000000:ℚ) (2740872945556,2746132815752), powerIntervalFromScaled (372430583464013043/500000000000000000:ℚ) (6490788399911,6494945152995)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB4T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5471897755616,5487265030166), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6289695921568,6303275015464)⟩,⟨powerIntervalFromScaled (375722640999440247/500000000000000000:ℚ) (6575147127148,6579232059001), powerIntervalFromScaled (909694243816323541/1000000000000000000:ℚ) (8703375305063,8705165852251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10764485887671,10768192088091)⟩,⟨powerIntervalFromScaled (152476787368090247/500000000000000000:ℚ) (1750739185232,1755263975568), powerIntervalFromScaled (489992949650323541/1000000000000000000:ℚ) (3510902137941,3516349855320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9678720813187,9680190980625)⟩,⟨powerIntervalFromScaled (206876842741390247/500000000000000000:ℚ) (2739361158491,2744620370526), powerIntervalFromScaled (606860635313023541/1000000000000000000:ℚ) (4805390348843,4810609615816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6289695921568,6303275015464), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7168688208175,7179795347417)⟩,⟨powerIntervalFromScaled (737015858729503571/1000000000000000000:ℚ) (6390724845555,6394964684941), powerIntervalFromScaled (911171982869011923/1000000000000000000:ℚ) (8724127815644,8725891849447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10764485887671,10768192088091), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885)⟩,⟨powerIntervalFromScaled (261894612382703571/1000000000000000000:ℚ) (1400306451609,1404390092682), powerIntervalFromScaled (463692986258711923/1000000000000000000:ℚ) (3237900384608,3243313363291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9678720813187,9680190980625), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10934818814511,10939386178690)⟩,⟨powerIntervalFromScaled (361056775602203571/1000000000000000000:ℚ) (2243029981075,2248001837560), powerIntervalFromScaled (572269493707111923/1000000000000000000:ℚ) (4408895908511,4414247565835)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7168688208175,7179795347417), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8109435942264,8117343922358)⟩,⟨powerIntervalFromScaled (726473193887443823/1000000000000000000:ℚ) (6257040079466,6261387296980), powerIntervalFromScaled (114573933389191173/125000000000000000:ℚ) (8800370463395,8802036463994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049)⟩,⟨powerIntervalFromScaled (222426167818343823/1000000000000000000:ℚ) (1101875564383,1105481310688), powerIntervalFromScaled (55167358225428673/125000000000000000:ℚ) (3011465302208,3016823693038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10934818814511,10939386178690), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12271193490515,12282935264240)⟩,⟨powerIntervalFromScaled (309914059699243823/1000000000000000000:ℚ) (1792683243282,1797253408253), powerIntervalFromScaled (67497300809991173/125000000000000000:ℚ) (4048728293021,4054154512707)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8109435942264,8117343922358), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9112472930492,9116412954312)⟩,⟨powerIntervalFromScaled (143985490063347973/200000000000000000:ℚ) (6174491901978,6178903318230), powerIntervalFromScaled (185206378397726453/200000000000000000:ℚ) (8933684077304,8935176319473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049), powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084)⟩,⟨powerIntervalFromScaled (37332753367907973/200000000000000000:ℚ) (851988767802,855102501645), powerIntervalFromScaled (84574497761246453/200000000000000000:ℚ) (2828400738450,2833696629055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12271193490515,12282935264240), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061)⟩,⟨powerIntervalFromScaled (52112930668367973/200000000000000000:ℚ) (1389884846728,1393953520292), powerIntervalFromScaled (101971227432706453/200000000000000000:ℚ) (3721696433674,3727149313825)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9112472930492,9116412954312), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10177471581332,10178308237943)⟩,⟨powerIntervalFromScaled (14347887522871343/20000000000000000:ℚ) (6142641209603,6147076960993), powerIntervalFromScaled (469782491478974693/500000000000000000:ℚ) (9125902089580,9127138628850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596)⟩,⟨powerIntervalFromScaled (3094230167565343/20000000000000000:ℚ) (646837027768,649465965423), powerIntervalFromScaled (204189306846524693/500000000000000000:ℚ) (2687303541095,2692539330681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15191632892779,15221346628352)⟩,⟨powerIntervalFromScaled (4261810742053343/20000000000000000:ℚ) (1034687257197,1038169884018), powerIntervalFromScaled (240909426611324693/500000000000000000:ℚ) (3425300236864,3430740566381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10177471581332,10178308237943), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11300968085917,11307428556598)⟩,⟨powerIntervalFromScaled (718569491606663693/1000000000000000000:ℚ) (6157410503382,6161835000789), powerIntervalFromScaled (119667490129951907/125000000000000000:ℚ) (9380340104319,9381228980167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800)⟩,⟨powerIntervalFromScaled (126664065786463693/1000000000000000000:ℚ) (482317027764,484487887633), powerIntervalFromScaled (49741853908314407/125000000000000000:ℚ) (2587070090948,2592256547294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15191632892779,15221346628352), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376)⟩,⟨powerIntervalFromScaled (167565435128863693/1000000000000000000:ℚ) (727199886581,730028796459), powerIntervalFromScaled (56990473736864407/125000000000000000:ℚ) (3158610764644,3164007385281)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11300968085917,11307428556598), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11886265402848,11895867075625)⟩,⟨powerIntervalFromScaled (392184792817088029/500000000000000000:ℚ) (7002149419280,7005846649666), powerIntervalFromScaled (56942264810231571/62500000000000000:ℚ) (8722782738838,8724548493325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411)⟩,⟨powerIntervalFromScaled (88890584727788029/500000000000000000:ℚ) (793167818652,796150943100), powerIntervalFromScaled (20179803672362821/62500000000000000:ℚ) (1903771929781,1908455325546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17600961054982,17647522661777)⟩,⟨powerIntervalFromScaled (104602013509488029/500000000000000000:ℚ) (1007115789016,1010546041704), powerIntervalFromScaled (22717962311081571/62500000000000000:ℚ) (2265220860507,2270208799312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11886265402848,11895867075625), powerIntervalFromScaled (950273073/856582400:ℚ) (12487331802843,12500300241524)⟩,⟨powerIntervalFromScaled (790244230485192747/1000000000000000000:ℚ) (7079233807233,7082856871158), powerIntervalFromScaled (460641150597901539/500000000000000000:ℚ) (8866532612950,8868112749686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147)⟩,⟨powerIntervalFromScaled (168926172322892747/1000000000000000000:ℚ) (735881122075,738730817336), powerIntervalFromScaled (159309918231651539/500000000000000000:ℚ) (1867055814925,1871702878405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17600961054982,17647522661777), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18446149296905,18499000726179)⟩,⟨powerIntervalFromScaled (190374182019692747/1000000000000000000:ℚ) (876952959621,880120277882), powerIntervalFromScaled (174906367991201539/500000000000000000:ℚ) (2141286064874,2146179967641)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12487331802843,12500300241524), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13104218263070,13120783460301)⟩,⟨powerIntervalFromScaled (9964959880618363/12500000000000000:ℚ) (7170808606359,7174341948705), powerIntervalFromScaled (29142934228347927/31250000000000000:ℚ) (9026441065835,9027810671463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969)⟩,⟨powerIntervalFromScaled (2013790796033363/12500000000000000:ℚ) (686423822309,689153012397), powerIntervalFromScaled (4928210278903651/15625000000000000:ℚ) (1839483663149,1844102739976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18446149296905,18499000726179), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19312486007748,19371973869120)⟩,⟨powerIntervalFromScaled (2150971869594613/12500000000000000:ℚ) (756113052752,759010601983), powerIntervalFromScaled (10521629559404177/31250000000000000:ℚ) (2024481535124,2029277083872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13104218263070,13120783460301), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (80523551150250381/100000000000000000:ℚ) (7277155694248,7280582671283), powerIntervalFromScaled (472479086846612769/500000000000000000:ℚ) (9202866882699,9203999351306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (15432148331750381/100000000000000000:ℚ) (644445779632,647068548433), powerIntervalFromScaled (156620822296862769/500000000000000000:ℚ) (1820996731252,1825596700595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19312486007748,19371973869120), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (15432148331750381/100000000000000000:ℚ) (644445779632,647068548433), powerIntervalFromScaled (162065699612712769/500000000000000000:ℚ) (1914635494704,1919329438263)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T20Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T20Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343501143598959753/500000000000000000:ℚ) (5764616466393,5769322012935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (415781385875159753/500000000000000000:ℚ) (7628915648279,7631974600836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343501143598959753/500000000000000000:ℚ) (5764616466393,5769322012935)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4327980913771,4344872463586)⟩,⟨powerIntervalFromScaled (218676342288186957/500000000000000000:ℚ) (2971639945746,2976986178956), powerIntervalFromScaled (154008301474436227/250000000000000000:ℚ) (4912338570941,4917513657701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515)⟩,⟨powerIntervalFromScaled (273384865841736957/500000000000000000:ℚ) (4123663194699,4129077676505), powerIntervalFromScaled (186670256209086227/250000000000000000:ℚ) (6514070556725,6518207649104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884)⟩,⟨powerIntervalFromScaled (166585557773286957/500000000000000000:ℚ) (1993492928783,1998260729927), powerIntervalFromScaled (134852757704311227/250000000000000000:ℚ) (4042487753105,4047914858181)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4327980913771,4344872463586), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4634917414725,4651524291313)⟩,⟨powerIntervalFromScaled (32768938026211841/62500000000000000:ℚ) (3877448734130,3882894006869), powerIntervalFromScaled (602397117522200251/1000000000000000000:ℚ) (4753619545799,4758858938074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347)⟩,⟨powerIntervalFromScaled (38766315325999341/62500000000000000:ℚ) (4961885131102,4967038577063), powerIntervalFromScaled (711827479702700251/1000000000000000000:ℚ) (6072828098366,6077316332743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346)⟩,⟨powerIntervalFromScaled (25313559732255591/62500000000000000:ℚ) (2654907956284,2660128417452), powerIntervalFromScaled (498081386814200251/1000000000000000000:ℚ) (3596266441927,3601718447362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4634917414725,4651524291313), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (134294759569050363/250000000000000000:ℚ) (4017967941893,4023398387393), powerIntervalFromScaled (606950201974750551/1000000000000000000:ℚ) (4806431028206,4811649882130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (154447857267425363/250000000000000000:ℚ) (4932924165189,4938090350056), powerIntervalFromScaled (702962607012450551/1000000000000000000:ℚ) (5962181956703,5966750931960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144)⟩,⟨powerIntervalFromScaled (100477897335325363/250000000000000000:ℚ) (2625093614771,2630299451365), powerIntervalFromScaled (487468463987650551/1000000000000000000:ℚ) (3484393092107,3489838855673)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5116478066118,5132450144236)⟩,⟨powerIntervalFromScaled (278198887967398207/500000000000000000:ℚ) (4230645086725,4236039324693), powerIntervalFromScaled (23576632207996969/40000000000000000:ℚ) (4604073349674,4609366154632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258)⟩,⟨powerIntervalFromScaled (314311960216298207/500000000000000000:ℚ) (5060355690239,5065463958968), powerIntervalFromScaled (26804331153544969/40000000000000000:ℚ) (5557818006829,5562655762708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265)⟩,⟨powerIntervalFromScaled (206404540465948207/500000000000000000:ℚ) (2730189634382,2735444827035), powerIntervalFromScaled (18155213877680969/40000000000000000:ℚ) (3137860346217,3143252201998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5116478066118,5132450144236), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5282665950776,5298369036925)⟩,⟨powerIntervalFromScaled (277116903701616341/500000000000000000:ℚ) (4206524219024,4211923374796), powerIntervalFromScaled (585200198262097189/1000000000000000000:ℚ) (4555837584436,4561146094427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701)⟩,⟨powerIntervalFromScaled (308797524562816341/500000000000000000:ℚ) (4930623553569,4935790739620), powerIntervalFromScaled (657513051505297189/1000000000000000000:ℚ) (5405214905542,5410142941048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765)⟩,⟨powerIntervalFromScaled (201051307709616341/500000000000000000:ℚ) (2626924541739,2632131290847), powerIntervalFromScaled (441303137873697189/1000000000000000000:ℚ) (3011107600346,3016465885468)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5282665950776,5298369036925), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5623581365687,5638657470944)⟩,⟨powerIntervalFromScaled (266230812284038609/500000000000000000:ℚ) (3966300871282,3971737628436), powerIntervalFromScaled (293262347779810807/500000000000000000:ℚ) (4570975296067,4576278958435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701), powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886)⟩,⟨powerIntervalFromScaled (288324155386938609/500000000000000000:ℚ) (4458483909807,4463821805214), powerIntervalFromScaled (324987435240810807/500000000000000000:ℚ) (5314532350214,5319511023341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147)⟩,⟨powerIntervalFromScaled (181289548623888609/500000000000000000:ℚ) (2256920202746,2261902163739), powerIntervalFromScaled (217020955545010807/500000000000000000:ℚ) (2938691124619,2944026702072)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5623581365687,5638657470944), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5975924309198,5990251608234)⟩,⟨powerIntervalFromScaled (515495100510871281/1000000000000000000:ℚ) (3782248234187,3787699282200), powerIntervalFromScaled (562425621486328511/1000000000000000000:ℚ) (4298066059107,4303445474588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5744704784650,5759534719541)⟩,⟨powerIntervalFromScaled (538566789380171281/1000000000000000000:ℚ) (4033207655546,4038636050864), powerIntervalFromScaled (606691767560028511/1000000000000000000:ℚ) (4803428461499,4808648506245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7866732598826,7875516856893)⟩,⟨powerIntervalFromScaled (326968575644971281/1000000000000000000:ℚ) (1939276199625,1943993729721), powerIntervalFromScaled (392096214248128511/1000000000000000000:ℚ) (2531565766084,2536722442013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5975924309198,5990251608234), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (15293200762863901/31250000000000000:ℚ) (3504485287574,3509932559292), powerIntervalFromScaled (265048784540212769/500000000000000000:ℚ) (3940488982963,3945928520707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5744704784650,5759534719541), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (15293200762863901/31250000000000000:ℚ) (3504485287574,3509932559292), powerIntervalFromScaled (276609760767612769/500000000000000000:ℚ) (4195233519990,4200634907419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7866732598826,7875516856893), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (4395536461302263/15625000000000000:ℚ) (1555266723765,1559559788099), powerIntervalFromScaled (170508370058812769/500000000000000000:ℚ) (2062749952057,2067578797508)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7101998266258,7113311299888)⟩,⟨powerIntervalFromScaled (260224293757/625000000000:ℚ) (2764706579441,2769976662830), powerIntervalFromScaled (506885404686828719/1000000000000000000:ℚ) (3689921806235,3695375065497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728)⟩,⟨powerIntervalFromScaled (56919363973/156250000000:ℚ) (2272508095233,2277501244850), powerIntervalFromScaled (506885404686828719/1000000000000000000:ℚ) (3689921806235,3695375065497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9610161729941,9611939284379)⟩,⟨powerIntervalFromScaled (1664960715621/10000000000000:ℚ) (720400623586,723213146699), powerIntervalFromScaled (298143028178828719/1000000000000000000:ℚ) (1693669645685,1698130298475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7101998266258,7113311299888), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832)⟩,⟨powerIntervalFromScaled (174327311389789193/500000000000000000:ℚ) (2130892376358,2135777917889), powerIntervalFromScaled (237768691507901793/500000000000000000:ℚ) (3359977547710,3365410111662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728), powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895)⟩,⟨powerIntervalFromScaled (118249858986639193/500000000000000000:ℚ) (1205669061012,1209453173540), powerIntervalFromScaled (211646791781701793/500000000000000000:ℚ) (2832534336405,2837831827869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9610161729941,9611939284379), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (26463297255239193/500000000000000000:ℚ) (134047867413,134906827031), powerIntervalFromScaled (112360518323751793/500000000000000000:ℚ) (1118596638286,1122232065496)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8332602783014,8339675288057)⟩,⟨powerIntervalFromScaled (350970527747049449/1000000000000000000:ℚ) (2151692953813,2156595153502), powerIntervalFromScaled (107548910201024637/250000000000000000:ℚ) (2900560281355,2905882843447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791021502238,9791983314713)⟩,⟨powerIntervalFromScaled (205739725081449449/1000000000000000000:ℚ) (982740351058,986123368635), powerIntervalFromScaled (79400950471874637/250000000000000000:ℚ) (1858326403298,1862964671876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11533685094210,11541377867013)⟩,⟨powerIntervalFromScaled (30800269851449449/1000000000000000000:ℚ) (60571954526,61031862655), powerIntervalFromScaled (33507457476874637/250000000000000000:ℚ) (524024611181,526318529668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8332602783014,8339675288057), powerIntervalFromScaled (355453673/377904000:ℚ) (8766238103312,8771608653894)⟩,⟨powerIntervalFromScaled (343023925711299749/1000000000000000000:ℚ) (2080588952063,2085432958040), powerIntervalFromScaled (27041517759244409/62500000000000000:ℚ) (2925015492405,2930346486713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791021502238,9791983314713), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717)⟩,⟨powerIntervalFromScaled (162399767428999749/1000000000000000000:ℚ) (694544501101,697293830912), powerIntervalFromScaled (17926400764094409/62500000000000000:ℚ) (1600152056682,1604501397798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11533685094210,11541377867013), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7034753314269409/62500000000000000:ℚ) (405586297165,407516377622)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8766238103312,8771608653894), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9211660464293,9215179346562)⟩,⟨powerIntervalFromScaled (85764352585688773/250000000000000000:ℚ) (2080886963670,2085731220981), powerIntervalFromScaled (221661730023124283/500000000000000000:ℚ) (3031355952283,3036720122340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124)⟩,⟨powerIntervalFromScaled (31211514121638773/250000000000000000:ℚ) (472193577714,474333776976), powerIntervalFromScaled (131219299062774283/500000000000000000:ℚ) (1404576281325,1408666021453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176), powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49181674521774283/500000000000000000:ℚ) (332808695970,334490418898)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9211660464293,9215179346562), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9438804575819,9441340475871)⟩,⟨powerIntervalFromScaled (374230424471663489/1000000000000000000:ℚ) (2364130131771,2369185876976), powerIntervalFromScaled (429369556910113893/1000000000000000000:ℚ) (2892391430621,2897711108127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11810112658777,11819297822938)⟩,⟨powerIntervalFromScaled (136434689764963489/1000000000000000000:ℚ) (537878349588,540212032314), powerIntervalFromScaled (211499434536713893/1000000000000000000:ℚ) (1023371082169,1026832346640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13278316595137,13295921856694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58644421613013893/1000000000000000000:ℚ) (155823053606,156786583585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9438804575819,9441340475871), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (190905507946111061/500000000000000000:ℚ) (2434728479733,2439828855704), powerIntervalFromScaled (219829805741563043/500000000000000000:ℚ) (2994667536550,3000020895232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11810112658777,11819297822938), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (61950772575111061/500000000000000000:ℚ) (466961202084,469085428219), powerIntervalFromScaled (101264401593663043/500000000000000000:ℚ) (960318301940,963657077828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13278316595137,13295921856694), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27854204775663043/500000000000000000:ℚ) (144511504729,145421322478)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901983810420,9902437468506)⟩,⟨powerIntervalFromScaled (195764518347340247/500000000000000000:ℚ) (2526194401491,2531348100365), powerIntervalFromScaled (452091540643340993/1000000000000000000:ℚ) (3119731463141,3125118989683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124)⟩,⟨powerIntervalFromScaled (56487440666440247/500000000000000000:ℚ) (407802673390,409739993369), powerIntervalFromScaled (195186117746740993/1000000000000000000:ℚ) (909668180358,912904127604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54684647019640993/1000000000000000000:ℚ) (140631592901,141522688564)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901983810420,9902437468506), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10137382465564,10138028850055)⟩,⟨powerIntervalFromScaled (201671524356620707/500000000000000000:ℚ) (2638823603778,2644036237220), powerIntervalFromScaled (466685638335923541/1000000000000000000:ℚ) (3268608891899,3274027429253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124), powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254)⟩,⟨powerIntervalFromScaled (51838164696670707/500000000000000000:ℚ) (359514834412,361290196215), powerIntervalFromScaled (189490281992223541/1000000000000000000:ℚ) (870985142580,874139748308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55592993306523541/1000000000000000000:ℚ) (144072414145,144980120970)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10137382465564,10138028850055), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10375264480241,10377050704974)⟩,⟨powerIntervalFromScaled (417290322973803571/1000000000000000000:ℚ) (2773786559248,2779060453355), powerIntervalFromScaled (15110181689694657/31250000000000000:ℚ) (3443120470753,3448562596844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559)⟩,⟨powerIntervalFromScaled (96026321715303571/1000000000000000000:ℚ) (321271158337,322911456364), powerIntervalFromScaled (2897799979973891/15625000000000000:ℚ) (843933777320,847029991322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (456658516866633/7812500000000000:ℚ) (155074562598,156034577179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10375264480241,10377050704974), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10616087972659,10619054218900)⟩,⟨powerIntervalFromScaled (86687414681947399/200000000000000000:ℚ) (2932684430308,2938018006364), powerIntervalFromScaled (502615127001711923/1000000000000000000:ℚ) (3644399694905,3649852790147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778)⟩,⟨powerIntervalFromScaled (18008844344387399/200000000000000000:ℚ) (292337019864,293870670215), powerIntervalFromScaled (183109872887711923/1000000000000000000:ℚ) (828294059712,831355929949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131), powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63280465500311923/1000000000000000000:ℚ) (174226937651,175275281114)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10616087972659,10619054218900), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10859857361783,10864044191371)⟩,⟨powerIntervalFromScaled (451803166986143823/1000000000000000000:ℚ) (3116812036577,3122198851383), powerIntervalFromScaled (261962885594514603/500000000000000000:ℚ) (3873355928565,3878801521427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351)⟩,⟨powerIntervalFromScaled (85748433388143823/1000000000000000000:ℚ) (272103270480,273559833775), powerIntervalFromScaled (91229249736414603/500000000000000000:ℚ) (823974322265,827026629734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15545491758556,15577573634575)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35047310905014603/500000000000000000:ℚ) (202434729892,203607540686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10859857361783,10864044191371), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11106577026228,11112025378606)⟩,⟨powerIntervalFromScaled (118101895870761261/250000000000000000:ℚ) (3327579788720,3333007805527), powerIntervalFromScaled (68434318969091173/125000000000000000:ℚ) (4131465152747,4136878295894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849)⟩,⟨powerIntervalFromScaled (20789123639686261/250000000000000000:ℚ) (260120607254,261530473846), powerIntervalFromScaled (22940067361916173/125000000000000000:ℚ) (831021183412,834089073554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15545491758556,15577573634575), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9863889009428673/125000000000000000:ℚ) (240869696614,242202805993)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11106577026228,11112025378606), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11356251305050,11363002494354)⟩,⟨powerIntervalFromScaled (99053699262507973/200000000000000000:ℚ) (3566505529398,3571956384369), powerIntervalFromScaled (573277584963485803/1000000000000000000:ℚ) (4420296401389,4425644967567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086)⟩,⟨powerIntervalFromScaled (16457031427867973/200000000000000000:ℚ) (256131145626,257525284877), powerIntervalFromScaled (186310782308985803/1000000000000000000:ℚ) (849625823952,852734430088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16343623410578,16381184494523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (89745605561385803/1000000000000000000:ℚ) (290915606778,292443911535)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11356251305050,11363002494354), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11608884498512,11616980210704)⟩,⟨powerIntervalFromScaled (520403342552156999/1000000000000000000:ℚ) (3835206137198,3840654404954), powerIntervalFromScaled (120270071142006453/200000000000000000:ℚ) (4741504393770,4746748375460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925)⟩,⟨powerIntervalFromScaled (83150456530056999/1000000000000000000:ℚ) (260092894335,261502651992), powerIntervalFromScaled (38168681696326453/200000000000000000:ℚ) (880126299124,883300352597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16343623410578,16381184494523), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137)⟩,⟨powerIntervalFromScaled (2990668508856999/1000000000000000000:ℚ) (1977974751,2003120206), powerIntervalFromScaled (20522629031446453/200000000000000000:ℚ) (354118263545,355874948619)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11608884498512,11616980210704), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11864480868823,11873963158884)⟩,⟨powerIntervalFromScaled (10956577680989343/20000000000000000:ℚ) (4135389183767,4140801645379), powerIntervalFromScaled (631707767930783207/1000000000000000000:ℚ) (5096822349404,5101913164791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806)⟩,⟨powerIntervalFromScaled (1715355443145343/20000000000000000:ℚ) (272193318705,273650229905), powerIntervalFromScaled (197132033666283207/1000000000000000000:ℚ) (923005933744,926269355733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17163075776839,17206453249399)⟩,⟨powerIntervalFromScaled (291597499959343/20000000000000000:ℚ) (20215981374,20402613420), powerIntervalFromScaled (117528197690183207/1000000000000000000:ℚ) (432144537561,434160210046)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11864480868823,11873963158884), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12123044640862,12133955930025)⟩,⟨powerIntervalFromScaled (577561261071541069/1000000000000000000:ℚ) (4468844864210,4474179780736), powerIntervalFromScaled (332182094562424693/500000000000000000:ℚ) (5488055122318,5492934929853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806), powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993)⟩,⟨powerIntervalFromScaled (90151880574741069/1000000000000000000:ℚ) (292850016914,294385593996), powerIntervalFromScaled (102594877788424693/500000000000000000:ℚ) (978888196901,982263668169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17163075776839,17206453249399), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790)⟩,⟨powerIntervalFromScaled (28233589695041069/1000000000000000000:ℚ) (53312005943,53726950570), powerIntervalFromScaled (67252349161624693/500000000000000000:ℚ) (526751067313,529052854072)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12123044640862,12133955930025), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12384580002874,12396963075915)⟩,⟨powerIntervalFromScaled (609616039674963693/1000000000000000000:ℚ) (4837438355778,4842644750035), powerIntervalFromScaled (174833372460342807/250000000000000000:ℚ) (5917072747255,5921673770684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581)⟩,⟨powerIntervalFromScaled (96317002308363693/1000000000000000000:ℚ) (322699132158,324344590206), powerIntervalFromScaled (53757298091117807/250000000000000000:ℚ) (1048528723399,1052037230215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18003917209530,18053454300320)⟩,⟨powerIntervalFromScaled (43966917234463693/1000000000000000000:ℚ) (102111052407,102806799022), powerIntervalFromScaled (38389022483767807/250000000000000000:ℚ) (639761351626,642371997477)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12384580002874,12396963075915), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12649091107156,12662989109721)⟩,⟨powerIntervalFromScaled (322004126875807593/500000000000000000:ℚ) (5243102703723,5248119652580), powerIntervalFromScaled (92078634860676907/125000000000000000:ℚ) (6385804453190,6390048318631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249)⟩,⟨powerIntervalFromScaled (52138421699407593/500000000000000000:ℚ) (362574422465,364360319445), powerIntervalFromScaled (28332814666614407/125000000000000000:ℚ) (1132805299698,1136465656413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18003917209530,18053454300320), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338)⟩,⟨powerIntervalFromScaled (30897217444957593/500000000000000000:ℚ) (168256725498,169277888194), powerIntervalFromScaled (21836919777476907/125000000000000000:ℚ) (773049382166,775986371366)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12649091107156,12662989109721), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12916582070713,12932038506698)⟩,⟨powerIntervalFromScaled (340376221263438029/500000000000000000:ℚ) (5687832287302,5692588226344), powerIntervalFromScaled (48516495927487821/62500000000000000:ℚ) (6896233169826,6900030256071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795)⟩,⟨powerIntervalFromScaled (57022316208588029/500000000000000000:ℚ) (413481059712,415436845993), powerIntervalFromScaled (15006343124412821/62500000000000000:ℚ) (1232706655369,1236535006143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338), powerIntervalFromScaled (23047498903/17131648000:ℚ) (18866214744720,18922260632305)⟩,⟨powerIntervalFromScaled (40865114983088029/500000000000000000:ℚ) (253600641328,254984756962), powerIntervalFromScaled (12370941444206571/62500000000000000:ℚ) (928528074668,931802787863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12916582070713,12932038506698), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13187056975903,13204115704872)⟩,⟨powerIntervalFromScaled (719862684150392747/1000000000000000000:ℚ) (6173676883549,6178088925543), powerIntervalFromScaled (409125317204651539/500000000000000000:ℚ) (7450390530256,7453639333219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447)⟩,⟨powerIntervalFromScaled (125633153592892747/1000000000000000000:ℚ) (476568073269,478721560606), powerIntervalFromScaled (127678741971651539/500000000000000000:ℚ) (1349320820265,1353330123986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (18866214744720,18922260632305), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19305430152906,19364863213496)⟩,⟨powerIntervalFromScaled (103787933287992747/1000000000000000000:ℚ) (360082825632,361860146133), powerIntervalFromScaled (111643683504301539/500000000000000000:ℚ) (1108141105605,1111758017427)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13187056975903,13204115704872), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13460519871058,13479225105712)⟩,⟨powerIntervalFromScaled (9516907823854613/12500000000000000:ℚ) (6702736320539,6706709588746), powerIntervalFromScaled (26956293062535427/31250000000000000:ℚ) (8050352356626,8052938868526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980)⟩,⟨powerIntervalFromScaled (1738184707269613/12500000000000000:ℚ) (553102340847,555479109994), powerIntervalFromScaled (8513797251341677/31250000000000000:ℚ) (1483823661502,1488023164810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19305430152906,19364863213496), powerIntervalFromScaled (4155155623/3023232000:ℚ) (19750034155962,19812943871660)⟩,⟨powerIntervalFromScaled (1599759366419613/12500000000000000:ℚ) (489691450502,491884445944), powerIntervalFromScaled (1959094221100263/7812500000000000:ℚ) (1313857124751,1317813043053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13460519871058,13479225105712), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (80523551150250381/100000000000000000:ℚ) (7277155694248,7280582671283), powerIntervalFromScaled (454664006447212769/500000000000000000:ℚ) (8698234604661,8700031708295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (15432148331750381/100000000000000000:ℚ) (644445779632,647068548433), powerIntervalFromScaled (145682124570712769/500000000000000000:ℚ) (1637468043493,1641862747107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (19750034155962,19812943871660), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (15432148331750381/100000000000000000:ℚ) (644445779632,647068548433), powerIntervalFromScaled (140188292202012769/500000000000000000:ℚ) (1547665614452,1551948959862)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T20Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T20Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T20Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T20Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T20Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T20Pack4Fast.wy smallRowParametersB4T20Pack4Fast.wz smallRowParametersB4T20Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T21Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9014732273129/8000000000000:ℚ),(7481748273129/8000000000000:ℚ),(-653593/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (85987307/1606092000:ℚ) (18476829315,19025707151)⟩,⟨powerIntervalFromScaled (923841465637231/500000000000000000:ℚ) (975776944,989216556), powerIntervalFromScaled (530837448185859753/500000000000000000:ℚ) (10916430163106,10917850215919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (18476829315,19025707151), powerIntervalFromScaled (477677323/3212184000:ℚ) (166156965067,169353902569)⟩,⟨powerIntervalFromScaled (427452270339036957/500000000000000000:ℚ) (7945174302445,7947881846794), powerIntervalFromScaled (1072344514162350551/1000000000000000000:ℚ) (11077540005696,11079221805194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961)⟩,⟨powerIntervalFromScaled (351724632669436957/500000000000000000:ℚ) (5968239315070,5972803948275), powerIntervalFromScaled (1000601583303350551/1000000000000000000:ℚ) (10008815127867,10008828210525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296)⟩,⟨powerIntervalFromScaled (373672488902686957/500000000000000000:ℚ) (6522571375155,6526701258269), powerIntervalFromScaled (1046724176702450551/1000000000000000000:ℚ) (10691941163814,10693002403972)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (166156965067,169353902569), powerIntervalFromScaled (853453743/4282912000:ℚ) (311743780676,316813288640)⟩,⟨powerIntervalFromScaled (518980730747198207/500000000000000000:ℚ) (10561056884414,10561912147887), powerIntervalFromScaled (1080232308367197189/1000000000000000000:ℚ) (11197125351778,11199003689426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1983541108839,1998521942818)⟩,⟨powerIntervalFromScaled (434895298038298207/500000000000000000:ℚ) (8148990729216,8151461886150), powerIntervalFromScaled (929853309004497189/1000000000000000000:ℚ) (8987829678653,8989250505596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261)⟩,⟨powerIntervalFromScaled (453373872566148207/500000000000000000:ℚ) (8662043400896,8663886535420), powerIntervalFromScaled (973559245283797189/1000000000000000000:ℚ) (9614445626489,9615005595927)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (311743780676,316813288640), powerIntervalFromScaled (1154074879/5139494400:ℚ) (403017792339,409082671845)⟩,⟨powerIntervalFromScaled (527709552238988609/500000000000000000:ℚ) (10822317660818,10823586445379), powerIntervalFromScaled (537837689307704613/500000000000000000:ℚ) (11127988879655,11129753358989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1983541108839,1998521942818), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2151199064986,2166628300545)⟩,⟨powerIntervalFromScaled (439832270803988609/500000000000000000:ℚ) (8285086237416,8287395338549), powerIntervalFromScaled (454247822899554613/500000000000000000:ℚ) (8686554454735,8688366438516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1827158223618,1841661274961)⟩,⟨powerIntervalFromScaled (456080622083188609/500000000000000000:ℚ) (8738029220364,8739775452892), powerIntervalFromScaled (472665083792454613/500000000000000000:ℚ) (9208183093311,9209308338168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (403017792339,409082671845), powerIntervalFromScaled (1605006583/6424368000:ℚ) (506920409260,514000229311)⟩,⟨powerIntervalFromScaled (527529631901589299/500000000000000000:ℚ) (10816912069181,10818172202093), powerIntervalFromScaled (537244755701660807/500000000000000000:ℚ) (11110019535393,11111754526017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2151199064986,2166628300545), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2326152991158,2341985184523)⟩,⟨powerIntervalFromScaled (436130384140989299/500000000000000000:ℚ) (8182970477194,8185401485541), powerIntervalFromScaled (449835692069310807/500000000000000000:ℚ) (8563036375692,8565004289486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1827158223618,1841661274961), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956)⟩,⟨powerIntervalFromScaled (449813151069339299/500000000000000000:ℚ) (8562406785657,8564375487529), powerIntervalFromScaled (466037734137710807/500000000000000000:ℚ) (9019363294654,9020742307872)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (506920409260,514000229311), powerIntervalFromScaled (3859665103/12848736000:ℚ) (753410758331,762526471870)⟩,⟨powerIntervalFromScaled (1038267614147271281/1000000000000000000:ℚ) (10565621099073,10566483505009), powerIntervalFromScaled (1074091717129028511/1000000000000000000:ℚ) (11103993858114,11105718969925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2326152991158,2341985184523), powerIntervalFromScaled (232871063/428291200:ℚ) (2698107226596,2714597478849)⟩,⟨powerIntervalFromScaled (843060513449371281/1000000000000000000:ℚ) (7784187782262,7787076580729), powerIntervalFromScaled (892168458939228511/1000000000000000000:ℚ) (8458457959466,8460555834595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2547706304391,2563961252901)⟩,⟨powerIntervalFromScaled (858124136044171281/1000000000000000000:ℚ) (7989116795463,7991774022478), powerIntervalFromScaled (919468246951828511/1000000000000000000:ℚ) (8840927463521,8842540917020)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (753410758331,762526471870), powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952)⟩,⟨powerIntervalFromScaled (31822749418038901/31250000000000000:ℚ) (10269667069816,10270072464018), powerIntervalFromScaled (526174462083562769/500000000000000000:ℚ) (10776224419610,10777419560885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2698107226596,2714597478849), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (25407433092195151/31250000000000000:ℚ) (7380851291567,7384172340425), powerIntervalFromScaled (428939638670312769/500000000000000000:ℚ) (7985772142080,7988433211563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2547706304391,2563961252901), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (25407433092195151/31250000000000000:ℚ) (7380851291567,7384172340425), powerIntervalFromScaled (436459684780562769/500000000000000000:ℚ) (8192037812745,8194458072309)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1814291855172,1828752886531)⟩,⟨powerIntervalFromScaled (9448147113469/10000000000000:ℚ) (9200816905869,9201952158802), powerIntervalFromScaled (1035593698962428719/1000000000000000000:ℚ) (10525778731292,10526578887538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (698613189/1070728000:ℚ) (3992996082930,4010082504049)⟩,⟨powerIntervalFromScaled (7266817495951/10000000000000:ℚ) (6259675903571,6264021044502), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942)⟩,⟨powerIntervalFromScaled (3440432875529/5000000000000:ℚ) (5777971125292,5782667752210), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1814291855172,1828752886531), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2800252530477,2816880180877)⟩,⟨powerIntervalFromScaled (429450345637539193/500000000000000000:ℚ) (7999727120250,8002372144003), powerIntervalFromScaled (502154012062201793/500000000000000000:ℚ) (10063180749605,10063274771589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3992996082930,4010082504049), powerIntervalFromScaled (232871063/321218400:ℚ) (5008151854692,5024285823613)⟩,⟨powerIntervalFromScaled (319080063500739193/500000000000000000:ℚ) (5173391003913,5178443918907), powerIntervalFromScaled (393218800674301793/500000000000000000:ℚ) (7029254310035,7032925603994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942), powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186)⟩,⟨powerIntervalFromScaled (274705088872089193/500000000000000000:ℚ) (4152915575677,4158324926020), powerIntervalFromScaled (373909437566801793/500000000000000000:ℚ) (6528641004714,6532765730340)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2800252530477,2816880180877), powerIntervalFromScaled (310303069/513949440:ℚ) (3379568072039,3396663636014)⟩,⟨powerIntervalFromScaled (845271692951349449/1000000000000000000:ℚ) (7814162863029,7817018282870), powerIntervalFromScaled (235310418299149637/250000000000000000:ℚ) (9149807636081,9151011953046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5008151854692,5024285823613), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5562044790484,5577241339331)⟩,⟨powerIntervalFromScaled (627213922619649449/1000000000000000000:ℚ) (5043710195532,5048826301813), powerIntervalFromScaled (180112935193774637/250000000000000000:ℚ) (6181090842311,6185497186268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6747407145767,6759765476149)⟩,⟨powerIntervalFromScaled (508961508937849449/1000000000000000000:ℚ) (3712118460277,3717571497170), powerIntervalFromScaled (157884673563049637/250000000000000000:ℚ) (5094820884425,5099912667780)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3379568072039,3396663636014), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4017480482831,4034556958558)⟩,⟨powerIntervalFromScaled (816729095244899749/1000000000000000000:ℚ) (7430071503173,7433341515752), powerIntervalFromScaled (57997984702838159/62500000000000000:ℚ) (8961100273007,8962556415133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5562044790484,5577241339331), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6147121001291,6161049300144)⟩,⟨powerIntervalFromScaled (604079861086299749/1000000000000000000:ℚ) (4773116131569,4778348042284), powerIntervalFromScaled (44357505212556909/62500000000000000:ℚ) (6046466140840,6050973884943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6747407145767,6759765476149), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014)⟩,⟨powerIntervalFromScaled (453331435999299749/1000000000000000000:ℚ) (3132293781834,3137684324851), powerIntervalFromScaled (36948990492038159/62500000000000000:ℚ) (4624351726189,4629637704851)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4017480482831,4034556958558), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4714701572369,4731218724108)⟩,⟨powerIntervalFromScaled (197863368147038773/250000000000000000:ℚ) (7095134251496,7098741861886), powerIntervalFromScaled (459099611047174283/500000000000000000:ℚ) (8823029361002,8824666037928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6147121001291,6161049300144), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6763598912313,6775911360494)⟩,⟨powerIntervalFromScaled (146746052237388773/250000000000000000:ℚ) (4576230820943,4581532782936), powerIntervalFromScaled (352617585124174283/500000000000000000:ℚ) (5990484963756,5995033572767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014), powerIntervalFromScaled (159992501/171316480:ℚ) (8632687948680,8638593488423)⟩,⟨powerIntervalFromScaled (100178999039163773/250000000000000000:ℚ) (2613643457410,2618843544394), powerIntervalFromScaled (277022290453924283/500000000000000000:ℚ) (4204417078239,4209816653907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4714701572369,4731218724108), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5471897755616,5487265030166)⟩,⟨powerIntervalFromScaled (769637969042163489/1000000000000000000:ℚ) (6810034754225,6813911331535), powerIntervalFromScaled (456034955914063043/500000000000000000:ℚ) (8736745494866,8738493372625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6763598912313,6775911360494), powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441)⟩,⟨powerIntervalFromScaled (576162328514663489/1000000000000000000:ℚ) (4452971684861,4458311150564), powerIntervalFromScaled (353590088916863043/500000000000000000:ℚ) (6014742395537,6019273391858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8632687948680,8638593488423), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (351321973365063489/1000000000000000000:ℚ) (2154855123961,2159759829901), powerIntervalFromScaled (260135637098513043/500000000000000000:ℚ) (3833778106561,3839226463565)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5471897755616,5487265030166), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6289695921568,6303275015464)⟩,⟨powerIntervalFromScaled (375722640999440247/500000000000000000:ℚ) (6575147127148,6579232059001), powerIntervalFromScaled (909694243816323541/1000000000000000000:ℚ) (8703375305063,8705165852251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441), powerIntervalFromScaled (232871063/256974720:ℚ) (8091592754299,8099566315936)⟩,⟨powerIntervalFromScaled (285908075975840247/500000000000000000:ℚ) (4403772128857,4409125161237), powerIntervalFromScaled (715715153241623541/1000000000000000000:ℚ) (6121555718246,6126007445353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10764485887671,10768192088091)⟩,⟨powerIntervalFromScaled (152476787368090247/500000000000000000:ℚ) (1750739185232,1755263975568), powerIntervalFromScaled (489992949650323541/1000000000000000000:ℚ) (3510902137941,3516349855320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6289695921568,6303275015464), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7168688208175,7179795347417)⟩,⟨powerIntervalFromScaled (737015858729503571/1000000000000000000:ℚ) (6390724845555,6394964684941), powerIntervalFromScaled (911171982869011923/1000000000000000000:ℚ) (8724127815644,8725891849447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8091592754299,8099566315936), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8803506643842,8808726211928)⟩,⟨powerIntervalFromScaled (574122772278403571/1000000000000000000:ℚ) (4429861838254,4435207777249), powerIntervalFromScaled (730982299595911923/1000000000000000000:ℚ) (6314106981825,6318408874061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10764485887671,10768192088091), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885)⟩,⟨powerIntervalFromScaled (261894612382703571/1000000000000000000:ℚ) (1400306451609,1404390092682), powerIntervalFromScaled (463692986258711923/1000000000000000000:ℚ) (3237900384608,3243313363291)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7168688208175,7179795347417), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7631308671147,7640909771843)⟩,⟨powerIntervalFromScaled (774116608938943823/1000000000000000000:ℚ) (6868260401739,6872083459838), powerIntervalFromScaled (434332873818714603/500000000000000000:ℚ) (8133532215892,8136021568425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8803506643842,8808726211928), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9171526540348,9175216426556)⟩,⟨powerIntervalFromScaled (620685943467643823/1000000000000000000:ℚ) (4966873315674,4972024542202), powerIntervalFromScaled (352591952035364603/500000000000000000:ℚ) (5989846012900,5994395083874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12523210582621,12536384356376)⟩,⟨powerIntervalFromScaled (284569150485643823/1000000000000000000:ℚ) (1581741085885,1586067572420), powerIntervalFromScaled (196706573163664603/500000000000000000:ℚ) (2544051563646,2549215094565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7631308671147,7640909771843), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8109435942264,8117343922358)⟩,⟨powerIntervalFromScaled (192968932276961261/250000000000000000:ℚ) (6839107564635,6842957510819), powerIntervalFromScaled (108791177602041173/125000000000000000:ℚ) (8156398974731,8158861396332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9171526540348,9175216426556), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9547619243401,9549675234291)⟩,⟨powerIntervalFromScaled (157160649478636261/250000000000000000:ℚ) (5060576301338,5065684465647), powerIntervalFromScaled (89538454237028673/125000000000000000:ℚ) (6128992681273,6133438785913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12523210582621,12536384356376), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049)⟩,⟨powerIntervalFromScaled (66957175759686261/250000000000000000:ℚ) (1447106957116,1451256406716), powerIntervalFromScaled (47642403708616173/125000000000000000:ℚ) (2428445431090,2433541959366)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8109435942264,8117343922358), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8603135912708,8609158546942)⟩,⟨powerIntervalFromScaled (154130578210747973/200000000000000000:ℚ) (6823215656716,6827080182836), powerIntervalFromScaled (872991693359885803/1000000000000000000:ℚ) (8193033730165,8195452808223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9547619243401,9549675234291), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931807420584,9932123516490)⟩,⟨powerIntervalFromScaled (127671278819787973/200000000000000000:ℚ) (5175725753016,5180777485856), powerIntervalFromScaled (729173363246185803/1000000000000000000:ℚ) (6291193401915,6295513585329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13774722326277,13795351572511)⟩,⟨powerIntervalFromScaled (50406717699367973/200000000000000000:ℚ) (1323628462352,1327599230105), powerIntervalFromScaled (369832290177485803/1000000000000000000:ℚ) (2323474569847,2328503201399)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8603135912708,8609158546942), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9112472930492,9116412954312)⟩,⟨powerIntervalFromScaled (770460068191356999/1000000000000000000:ℚ) (6820710820720,6824577639893), powerIntervalFromScaled (175332378988846453/200000000000000000:ℚ) (8243623941896,8245982767140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931807420584,9932123516490), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10322581824523,10324113385402)⟩,⟨powerIntervalFromScaled (649690025082356999/1000000000000000000:ℚ) (5311115317800,5316095854474), powerIntervalFromScaled (148758948831326453/200000000000000000:ℚ) (6477157577316,6481325783664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13774722326277,13795351572511), powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084)⟩,⟨powerIntervalFromScaled (237196384714156999/1000000000000000000:ℚ) (1210883854194,1214676568443), powerIntervalFromScaled (71900650717466453/200000000000000000:ℚ) (2228883262532,2233844696852)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9112472930492,9116412954312), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9637509877016,9639165085712)⟩,⟨powerIntervalFromScaled (15426173827333343/20000000000000000:ℚ) (6831736922409,6835593637548), powerIntervalFromScaled (881348924732783207/1000000000000000000:ℚ) (8308374167584,8310655205679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10322581824523,10324113385402), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10721070390863,10724559109100)⟩,⟨powerIntervalFromScaled (13255385780557343/20000000000000000:ℚ) (5468734645423,5473625867522), powerIntervalFromScaled (760338035329683207/1000000000000000000:ℚ) (6689634317058,6693619218662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15089920939966,15118961120407)⟩,⟨powerIntervalFromScaled (4466581757943343/20000000000000000:ℚ) (1108444927659,1112062379568), powerIntervalFromScaled (350162555467883207/1000000000000000000:ℚ) (2144428746509,2149325162674)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9637509877016,9639165085712), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10177471581332,10178308237943)⟩,⟨powerIntervalFromScaled (773126030279741069/1000000000000000000:ℚ) (6855368549598,6859203520670), powerIntervalFromScaled (443530644152774693/500000000000000000:ℚ) (8387506925672,8389691885113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10721070390863,10724559109100), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11127609139584,11133166231898)⟩,⟨powerIntervalFromScaled (677640230884241069/1000000000000000000:ℚ) (5649718855928,5654499239765), powerIntervalFromScaled (389352618460424693/500000000000000000:ℚ) (6928079452651,6931846766239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15089920939966,15118961120407), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596)⟩,⟨powerIntervalFromScaled (210443162514441069/1000000000000000000:ℚ) (1015880629410,1019327651602), powerIntervalFromScaled (170910091005274693/500000000000000000:ℚ) (2069884724659,2074719660952)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10177471581332,10178308237943), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10731387841907,10734928168905)⟩,⟨powerIntervalFromScaled (775819530375963693/1000000000000000000:ℚ) (6890441034312,6894243512184), powerIntervalFromScaled (223472698948592807/250000000000000000:ℚ) (8482428293041,8484496547963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11127609139584,11133166231898), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11542217696356,11549956073651)⟩,⟨powerIntervalFromScaled (694316739901363693/1000000000000000000:ℚ) (5854895504758,5859539867272), powerIntervalFromScaled (199719259992292807/250000000000000000:ℚ) (7192995984290,7196507326982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16469187603348,16507627621151)⟩,⟨powerIntervalFromScaled (198549585151363693/1000000000000000000:ℚ) (932760997894,936044333193), powerIntervalFromScaled (83621426505317807/250000000000000000:ℚ) (2005044834086,2009823061862)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10731387841907,10734928168905), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11300968085917,11307428556598)⟩,⟨powerIntervalFromScaled (389782154531957593/500000000000000000:ℚ) (6939296981165,6943053755993), powerIntervalFromScaled (112743536872764407/125000000000000000:ℚ) (8594853607738,8596781605778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11542217696356,11549956073651), powerIntervalFromScaled (232871063/214145600:ℚ) (11964915397950,11974949643994)⟩,⟨powerIntervalFromScaled (356406100162157593/500000000000000000:ℚ) (6085158733868,6089637784508), powerIntervalFromScaled (102608163692151907/125000000000000000:ℚ) (7485348824784,7488560945451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16469187603348,16507627621151), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800)⟩,⟨powerIntervalFromScaled (93829441621857593/500000000000000000:ℚ) (858661500126,861789661696), powerIntervalFromScaled (41021039854751907/125000000000000000:ℚ) (1949726042138,1954453434494)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11300968085917,11307428556598), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11886265402848,11895867075625)⟩,⟨powerIntervalFromScaled (392184792817088029/500000000000000000:ℚ) (7002149419280,7005846649666), powerIntervalFromScaled (56942264810231571/62500000000000000:ℚ) (8722782738838,8724548493325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11964915397950,11974949643994), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12395721301280,12408167652005)⟩,⟨powerIntervalFromScaled (366569763998088029/500000000000000000:ℚ) (6341466993165,6345746883606), powerIntervalFromScaled (52792594110025321/62500000000000000:ℚ) (7806158607881,7809022957503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411)⟩,⟨powerIntervalFromScaled (88890584727788029/500000000000000000:ℚ) (793167818652,796150943100), powerIntervalFromScaled (20179803672362821/62500000000000000:ℚ) (1903771929781,1908455325546)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11886265402848,11895867075625), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12184824257702,12196080839394)⟩,⟨powerIntervalFromScaled (820666170698192747/1000000000000000000:ℚ) (7482684498748,7485899423654), powerIntervalFromScaled (443291188941367243/500000000000000000:ℚ) (8380863460884,8383056529074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12395721301280,12408167652005), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12614170709486,12627867211813)⟩,⟨powerIntervalFromScaled (777487533456292747/1000000000000000000:ℚ) (6912188920830,6915971117402), powerIntervalFromScaled (417818394019767243/500000000000000000:ℚ) (7683819501297,7686818817319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18283925647496,18335555419725)⟩,⟨powerIntervalFromScaled (206718712665092747/1000000000000000000:ℚ) (989609388010,993005806369), powerIntervalFromScaled (141959956575117243/500000000000000000:ℚ) (1576448897672,1580768756066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12184824257702,12196080839394), powerIntervalFromScaled (950273073/856582400:ℚ) (12487331802843,12500300241524)⟩,⟨powerIntervalFromScaled (824408442098943203/1000000000000000000:ℚ) (7532803700848,7535965640016), powerIntervalFromScaled (445713207855201539/500000000000000000:ℚ) (8448137358331,8450247955722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12614170709486,12627867211813), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12834654192017,12849630515408)⟩,⟨powerIntervalFromScaled (789475414710543203/1000000000000000000:ℚ) (7069130481959,7072763337784), powerIntervalFromScaled (424245885266001539/500000000000000000:ℚ) (7857880277066,7860686710733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18283925647496,18335555419725), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147)⟩,⟨powerIntervalFromScaled (203090383936643203/1000000000000000000:ℚ) (964227949680,967574495248), powerIntervalFromScaled (140758138365501539/500000000000000000:ℚ) (1556905165380,1561200317429)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12487331802843,12500300241524), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12793794378500,12808532173481)⟩,⟨powerIntervalFromScaled (10355273989143363/12500000000000000:ℚ) (7586673351721,7589777790092), powerIntervalFromScaled (896541199622508747/1000000000000000000:ℚ) (8519357013211,8521379439194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12834654192017,12849630515408), powerIntervalFromScaled (232871063/205579776:ℚ) (13057174056047,13073460070922)⟩,⟨powerIntervalFromScaled (10024114117342113/12500000000000000:ℚ) (7233354040141,7236825106810), powerIntervalFromScaled (861808960705108747/1000000000000000000:ℚ) (8039503566118,8042102656635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19038167030590,19095533318075)⟩,⟨powerIntervalFromScaled (2496522558400863/12500000000000000:ℚ) (940852408752,944152146331), powerIntervalFromScaled (279372762165208747/1000000000000000000:ℚ) (1539542091625,1543814988930)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12793794378500,12808532173481), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13104218263070,13120783460301)⟩,⟨powerIntervalFromScaled (416353808406474389/500000000000000000:ℚ) (7644331588130,7647373854755), powerIntervalFromScaled (14092619339709901/15625000000000000:ℚ) (8594564777470,8596493138642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13057174056047,13073460070922), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13281732592805,13299358369350)⟩,⟨powerIntervalFromScaled (407425062954024389/500000000000000000:ℚ) (7405003662163,7408299727996), powerIntervalFromScaled (27362177187085427/31250000000000000:ℚ) (8228834095029,8231210582583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19038167030590,19095533318075), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969)⟩,⟨powerIntervalFromScaled (98307045023074389/500000000000000000:ℚ) (919449793799,922705918555), powerIntervalFromScaled (1083946767704819/3906250000000000:ℚ) (1524345442307,1528598623402)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13104218263070,13120783460301), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13418609674413,13437060861974)⟩,⟨powerIntervalFromScaled (83726653278260381/100000000000000000:ℚ) (7705817990308,7708793248464), powerIntervalFromScaled (907586622780766801/1000000000000000000:ℚ) (8673804345893,8675632546389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13281732592805,13299358369350), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13508332077809,13527327884808)⟩,⟨powerIntervalFromScaled (82823983049920381/100000000000000000:ℚ) (7584226677152,7587333739418), powerIntervalFromScaled (889835189807266801/1000000000000000000:ℚ) (8426019556740,8428157356015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19808671052032,19872042830157)⟩,⟨powerIntervalFromScaled (19376833596430381/100000000000000000:ℚ) (899989398407,903205226595), powerIntervalFromScaled (275870093681266801/1000000000000000000:ℚ) (1511303340026,1515539421138)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13418609674413,13437060861974), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (842099647888402929/1000000000000000000:ℚ) (7771173585472,7774076822710), powerIntervalFromScaled (456759516279462769/500000000000000000:ℚ) (8757120754135,8758842485922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13508332077809,13527327884808), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (842099647888402929/1000000000000000000:ℚ) (7771173585472,7774076822710), powerIntervalFromScaled (452273396109662769/500000000000000000:ℚ) (8631210525995,8633092699817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19808671052032,19872042830157), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (191185619703402929/1000000000000000000:ℚ) (882442945851,885621905531), powerIntervalFromScaled (137256447398512769/500000000000000000:ℚ) (1500406352385,1504628018105)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T21Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T21Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343501143598959753/500000000000000000:ℚ) (5764616466393,5769322012935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (415781385875159753/500000000000000000:ℚ) (7628915648279,7631974600836)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4327980913771,4344872463586)⟩,⟨powerIntervalFromScaled (218676342288186957/500000000000000000:ℚ) (2971639945746,2976986178956), powerIntervalFromScaled (154008301474436227/250000000000000000:ℚ) (4912338570941,4917513657701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (232871063/642436800:ℚ) (1128399793966,1139908906680)⟩,⟨powerIntervalFromScaled (378924520133486957/500000000000000000:ℚ) (6657527069025,6661540318250), powerIntervalFromScaled (230241073714286227/250000000000000000:ℚ) (8862042288624,8863628275973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515)⟩,⟨powerIntervalFromScaled (273384865841736957/500000000000000000:ℚ) (4123663194699,4129077676505), powerIntervalFromScaled (186670256209086227/250000000000000000:ℚ) (6514070556725,6518207649104)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4327980913771,4344872463586), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4634917414725,4651524291313)⟩,⟨powerIntervalFromScaled (32768938026211841/62500000000000000:ℚ) (3877448734130,3882894006869), powerIntervalFromScaled (602397117522200251/1000000000000000000:ℚ) (4753619545799,4758858938074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1128399793966,1139908906680), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1385023911533,1397817564185)⟩,⟨powerIntervalFromScaled (53104605070761841/62500000000000000:ℚ) (7873945973689,7876734314913), powerIntervalFromScaled (922355229502700251/1000000000000000000:ℚ) (8881687956948,8883248322387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347)⟩,⟨powerIntervalFromScaled (38766315325999341/62500000000000000:ℚ) (4961885131102,4967038577063), powerIntervalFromScaled (711827479702700251/1000000000000000000:ℚ) (6072828098366,6077316332743)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4634917414725,4651524291313), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4792610257567,4809033739530)⟩,⟨powerIntervalFromScaled (138302424950675363/250000000000000000:ℚ) (4195124234923,4200525643734), powerIntervalFromScaled (295226112103712091/500000000000000000:ℚ) (4615957004607,4621245825183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1385023911533,1397817564185), powerIntervalFromScaled (5356034449/12848736000:ℚ) (1523924162158,1537317338596)⟩,⟨powerIntervalFromScaled (220095334974025363/250000000000000000:ℚ) (8294993996666,8297291170309), powerIntervalFromScaled (457720787263312091/500000000000000000:ℚ) (8784175836435,8785862742195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347), powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607)⟩,⟨powerIntervalFromScaled (160432986523750363/250000000000000000:ℚ) (5215933010547,5220964141180), powerIntervalFromScaled (343232314622562091/500000000000000000:ℚ) (5757998039849,5762707989896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4792610257567,4809033739530), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (556068494920011359/1000000000000000000:ℚ) (4226971894024,4232366894064), powerIntervalFromScaled (591180917690550551/1000000000000000000:ℚ) (4624318095306,4629604085398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/12848736000:ℚ) (1523924162158,1537317338596), powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961)⟩,⟨powerIntervalFromScaled (884611864803411359/1000000000000000000:ℚ) (8353546071625,8355772400381), powerIntervalFromScaled (918049527231450551/1000000000000000000:ℚ) (8820918852861,8822558264708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (636680885713511359/1000000000000000000:ℚ) (5155805080985,5160866850091), powerIntervalFromScaled (679772403832150551/1000000000000000000:ℚ) (5675821526204,5680585209500)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5116478066118,5132450144236)⟩,⟨powerIntervalFromScaled (278198887967398207/500000000000000000:ℚ) (4230645086725,4236039324693), powerIntervalFromScaled (23576632207996969/40000000000000000:ℚ) (4604073349674,4609366154632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961), powerIntervalFromScaled (232871063/513949440:ℚ) (1823137928266,1837627895370)⟩,⟨powerIntervalFromScaled (442940000410698207/500000000000000000:ℚ) (8371123090803,8373328033614), powerIntervalFromScaled (36709357603716969/40000000000000000:ℚ) (8816470000423,8818115174911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258)⟩,⟨powerIntervalFromScaled (314311960216298207/500000000000000000:ℚ) (5060355690239,5065463958968), powerIntervalFromScaled (26804331153544969/40000000000000000:ℚ) (5557818006829,5562655762708)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5116478066118,5132450144236), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5282665950776,5298369036925)⟩,⟨powerIntervalFromScaled (277116903701616341/500000000000000000:ℚ) (4206524219024,4211923374796), powerIntervalFromScaled (585200198262097189/1000000000000000000:ℚ) (4555837584436,4561146094427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1823137928266,1837627895370), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1983541108839,1998521942818)⟩,⟨powerIntervalFromScaled (442109258406966341/500000000000000000:ℚ) (8348096456945,8350329405136), powerIntervalFromScaled (914534212047297189/1000000000000000000:ℚ) (8771403613936,8773106975828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701)⟩,⟨powerIntervalFromScaled (308797524562816341/500000000000000000:ℚ) (4930623553569,4935790739620), powerIntervalFromScaled (657513051505297189/1000000000000000000:ℚ) (5405214905542,5410142941048)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5282665950776,5298369036925), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5451698298122,5467102886042)⟩,⟨powerIntervalFromScaled (274808541529138609/500000000000000000:ℚ) (4155210572724,4160619507540), powerIntervalFromScaled (289291580802704613/500000000000000000:ℚ) (4480451361265,4485782898565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1983541108839,1998521942818), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2151199064986,2166628300545)⟩,⟨powerIntervalFromScaled (439832270803988609/500000000000000000:ℚ) (8285086237416,8287395338549), powerIntervalFromScaled (454247822899554613/500000000000000000:ℚ) (8686554454735,8688366438516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4910677802190,4926948148046)⟩,⟨powerIntervalFromScaled (301816278428938609/500000000000000000:ℚ) (4767931100424,4773165012357), powerIntervalFromScaled (321016668263704613/500000000000000000:ℚ) (5219527782389,5224557048660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5451698298122,5467102886042), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5623581365687,5638657470944)⟩,⟨powerIntervalFromScaled (271296769819939299/500000000000000000:ℚ) (4077531619603,4082953568480), powerIntervalFromScaled (284810730412510807/500000000000000000:ℚ) (4378994039980,4384353597236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2151199064986,2166628300545), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2326152991158,2341985184523)⟩,⟨powerIntervalFromScaled (436130384140989299/500000000000000000:ℚ) (8182970477194,8185401485541), powerIntervalFromScaled (449835692069310807/500000000000000000:ℚ) (8563036375692,8565004289486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4910677802190,4926948148046), powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886)⟩,⟨powerIntervalFromScaled (293390112922839299/500000000000000000:ℚ) (4573897597622,4579200315611), powerIntervalFromScaled (311861755209110807/500000000000000000:ℚ) (5002579938718,5007715061881)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (3/32:ℚ) (61622348284,63098426824)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5623581365687,5638657470944), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5798321334116,5813038499147)⟩,⟨powerIntervalFromScaled (533216411419571281/1000000000000000000:ℚ) (3974553291269,3979989106866), powerIntervalFromScaled (139595693209415401/250000000000000000:ℚ) (4252809617518,4258199156956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2326152991158,2341985184523), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2508442804204,2524629611765)⟩,⟨powerIntervalFromScaled (862057300157771281/1000000000000000000:ℚ) (8042903019255,8045498170609), powerIntervalFromScaled (222031402572640401/250000000000000000:ℚ) (8402277244749,8404444148241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5458919451609,5474310740119)⟩,⟨powerIntervalFromScaled (567089187322371281/1000000000000000000:ℚ) (4350460029723,4355826843616), powerIntervalFromScaled (150662229727840401/250000000000000000:ℚ) (4756535347205,4761773628097)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (61622348284,63098426824), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5798321334116,5813038499147), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5975924309198,5990251608234)⟩,⟨powerIntervalFromScaled (65193661585260543/125000000000000000:ℚ) (3847604191243,3853051651084), powerIntervalFromScaled (544951624643428511/1000000000000000000:ℚ) (4103559480287,4108977310645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2508442804204,2524629611765), powerIntervalFromScaled (232871063/428291200:ℚ) (2698107226596,2714597478849)⟩,⟨powerIntervalFromScaled (106139338202573043/125000000000000000:ℚ) (7866346523831,7869143429254), powerIntervalFromScaled (873939477634628511/1000000000000000000:ℚ) (8206088527491,8208492101448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5458919451609,5474310740119), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5744704784650,5759534719541)⟩,⟨powerIntervalFromScaled (68077622693923043/125000000000000000:ℚ) (4099906759027,4105325182158), powerIntervalFromScaled (578891812894128511/1000000000000000000:ℚ) (4483958832098,4489289339433)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5975924309198,5990251608234), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (15293200762863901/31250000000000000:ℚ) (3504485287574,3509932559292), powerIntervalFromScaled (265048784540212769/500000000000000000:ℚ) (3940488982963,3945928520707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2698107226596,2714597478849), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (25407433092195151/31250000000000000:ℚ) (7380851291567,7384172340425), powerIntervalFromScaled (428939638670312769/500000000000000000:ℚ) (7985772142080,7988433211563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5744704784650,5759534719541), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (15293200762863901/31250000000000000:ℚ) (3504485287574,3509932559292), powerIntervalFromScaled (276609760767612769/500000000000000000:ℚ) (4195233519990,4200634907419)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7101998266258,7113311299888)⟩,⟨powerIntervalFromScaled (260224293757/625000000000:ℚ) (2764706579441,2769976662830), powerIntervalFromScaled (506885404686828719/1000000000000000000:ℚ) (3689921806235,3695375065497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (698613189/1070728000:ℚ) (3992996082930,4010082504049)⟩,⟨powerIntervalFromScaled (7266817495951/10000000000000:ℚ) (6259675903571,6264021044502), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728)⟩,⟨powerIntervalFromScaled (56919363973/156250000000:ℚ) (2272508095233,2277501244850), powerIntervalFromScaled (506885404686828719/1000000000000000000:ℚ) (3689921806235,3695375065497)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7101998266258,7113311299888), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7500525814297,7510566207438)⟩,⟨powerIntervalFromScaled (194766044309489193/500000000000000000:ℚ) (2507311569822,2512454668387), powerIntervalFromScaled (224426400855861391/500000000000000000:ℚ) (3086993309317,3092372621815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3992996082930,4010082504049), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4485214734906,4501972658160)⟩,⟨powerIntervalFromScaled (345195721773389193/500000000000000000:ℚ) (5806391765592,5811069258310), powerIntervalFromScaled (379876510022261391/500000000000000000:ℚ) (6682083383320,6686074972225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8314498473881,8321639798804)⟩,⟨powerIntervalFromScaled (154212364741189193/500000000000000000:ℚ) (1780056805749,1784613466248), powerIntervalFromScaled (198304501129661391/500000000000000000:ℚ) (2574432589386,2579612421726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7500525814297,7510566207438), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832)⟩,⟨powerIntervalFromScaled (366597908542902811/1000000000000000000:ℚ) (2293720215906,2298728336706), powerIntervalFromScaled (217842314105951793/500000000000000000:ℚ) (2955024823367,2960365751231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4485214734906,4501972658160), powerIntervalFromScaled (232871063/321218400:ℚ) (5008151854692,5024285823613)⟩,⟨powerIntervalFromScaled (656103412764802811/1000000000000000000:ℚ) (5388220162230,5393157860335), powerIntervalFromScaled (368607868075501793/500000000000000000:ℚ) (6393268044975,6397505801219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8314498473881,8321639798804), powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895)⟩,⟨powerIntervalFromScaled (254443003736602811/1000000000000000000:ℚ) (1342236583824,1346235334957), powerIntervalFromScaled (177143681126751793/500000000000000000:ℚ) (2181595324059,2186520949526)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8332602783014,8339675288057)⟩,⟨powerIntervalFromScaled (350970527747049449/1000000000000000000:ℚ) (2151692953813,2156595153502), powerIntervalFromScaled (107548910201024637/250000000000000000:ℚ) (2900560281355,2905882843447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5008151854692,5024285823613), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5562044790484,5577241339331)⟩,⟨powerIntervalFromScaled (627213922619649449/1000000000000000000:ℚ) (5043710195532,5048826301813), powerIntervalFromScaled (180112935193774637/250000000000000000:ℚ) (6181090842311,6185497186268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791021502238,9791983314713)⟩,⟨powerIntervalFromScaled (205739725081449449/1000000000000000000:ℚ) (982740351058,986123368635), powerIntervalFromScaled (79400950471874637/250000000000000000:ℚ) (1858326403298,1862964671876)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8332602783014,8339675288057), powerIntervalFromScaled (355453673/377904000:ℚ) (8766238103312,8771608653894)⟩,⟨powerIntervalFromScaled (343023925711299749/1000000000000000000:ℚ) (2080588952063,2085432958040), powerIntervalFromScaled (27041517759244409/62500000000000000:ℚ) (2925015492405,2930346486713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5562044790484,5577241339331), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6147121001291,6161049300144)⟩,⟨powerIntervalFromScaled (604079861086299749/1000000000000000000:ℚ) (4773116131569,4778348042284), powerIntervalFromScaled (44357505212556909/62500000000000000:ℚ) (6046466140840,6050973884943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791021502238,9791983314713), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717)⟩,⟨powerIntervalFromScaled (162399767428999749/1000000000000000000:ℚ) (694544501101,697293830912), powerIntervalFromScaled (17926400764094409/62500000000000000:ℚ) (1600152056682,1604501397798)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8766238103312,8771608653894), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9211660464293,9215179346562)⟩,⟨powerIntervalFromScaled (85764352585688773/250000000000000000:ℚ) (2080886963670,2085731220981), powerIntervalFromScaled (221661730023124283/500000000000000000:ℚ) (3031355952283,3036720122340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6147121001291,6161049300144), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6763598912313,6775911360494)⟩,⟨powerIntervalFromScaled (146746052237388773/250000000000000000:ℚ) (4576230820943,4581532782936), powerIntervalFromScaled (352617585124174283/500000000000000000:ℚ) (5990484963756,5995033572767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124)⟩,⟨powerIntervalFromScaled (31211514121638773/250000000000000000:ℚ) (472193577714,474333776976), powerIntervalFromScaled (131219299062774283/500000000000000000:ℚ) (1404576281325,1408666021453)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9211660464293,9215179346562), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9438804575819,9441340475871)⟩,⟨powerIntervalFromScaled (374230424471663489/1000000000000000000:ℚ) (2364130131771,2369185876976), powerIntervalFromScaled (429369556910113893/1000000000000000000:ℚ) (2892391430621,2897711108127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6763598912313,6775911360494), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7083679478721,7095048561425)⟩,⟨powerIntervalFromScaled (608859615916263489/1000000000000000000:ℚ) (4828633664320,4833843626564), powerIntervalFromScaled (674175712108113893/1000000000000000000:ℚ) (5607387041338,5612194129265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11810112658777,11819297822938)⟩,⟨powerIntervalFromScaled (136434689764963489/1000000000000000000:ℚ) (537878349588,540212032314), powerIntervalFromScaled (211499434536713893/1000000000000000000:ℚ) (1023371082169,1026832346640)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9438804575819,9441340475871), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (190905507946111061/500000000000000000:ℚ) (2434728479733,2439828855704), powerIntervalFromScaled (219829805741563043/500000000000000000:ℚ) (2994667536550,3000020895232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7083679478721,7095048561425), powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441)⟩,⟨powerIntervalFromScaled (303325685520911061/500000000000000000:ℚ) (4802959176926,4808179407539), powerIntervalFromScaled (337586060596463043/500000000000000000:ℚ) (5619551446853,5624350909416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11810112658777,11819297822938), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (61950772575111061/500000000000000000:ℚ) (466961202084,469085428219), powerIntervalFromScaled (101264401593663043/500000000000000000:ℚ) (960318301940,963657077828)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901983810420,9902437468506)⟩,⟨powerIntervalFromScaled (195764518347340247/500000000000000000:ℚ) (2526194401491,2531348100365), powerIntervalFromScaled (452091540643340993/1000000000000000000:ℚ) (3119731463141,3125118989683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7747651540056,7756853113554)⟩,⟨powerIntervalFromScaled (303043736094940247/500000000000000000:ℚ) (4796409913614,4801632731082), powerIntervalFromScaled (677813744234640993/1000000000000000000:ℚ) (5651841623309,5656620655653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124)⟩,⟨powerIntervalFromScaled (56487440666440247/500000000000000000:ℚ) (407802673390,409739993369), powerIntervalFromScaled (195186117746740993/1000000000000000000:ℚ) (909668180358,912904127604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901983810420,9902437468506), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10137382465564,10138028850055)⟩,⟨powerIntervalFromScaled (201671524356620707/500000000000000000:ℚ) (2638823603778,2644036237220), powerIntervalFromScaled (466685638335923541/1000000000000000000:ℚ) (3268608891899,3274027429253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7747651540056,7756853113554), powerIntervalFromScaled (232871063/256974720:ℚ) (8091592754299,8099566315936)⟩,⟨powerIntervalFromScaled (303594651062570707/500000000000000000:ℚ) (4809209495870,4814427245375), powerIntervalFromScaled (682118865372323541/1000000000000000000:ℚ) (5704591828187,5709336898345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124), powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254)⟩,⟨powerIntervalFromScaled (51838164696670707/500000000000000000:ℚ) (359514834412,361290196215), powerIntervalFromScaled (189490281992223541/1000000000000000000:ℚ) (870985142580,874139748308)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10137382465564,10138028850055), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10375264480241,10377050704974)⟩,⟨powerIntervalFromScaled (417290322973803571/1000000000000000000:ℚ) (2773786559248,2779060453355), powerIntervalFromScaled (15110181689694657/31250000000000000:ℚ) (3443120470753,3448562596844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8091592754299,8099566315936), powerIntervalFromScaled (232871063/251936000:ℚ) (8443536519763,8450183367389)⟩,⟨powerIntervalFromScaled (609977056732303571/1000000000000000000:ℚ) (4841642356056,4846847038324), powerIntervalFromScaled (10751637268698891/15625000000000000:ℚ) (5778195494346,5782891971017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559)⟩,⟨powerIntervalFromScaled (96026321715303571/1000000000000000000:ℚ) (321271158337,322911456364), powerIntervalFromScaled (2897799979973891/15625000000000000:ℚ) (843933777320,847029991322)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10375264480241,10377050704974), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10495308264592,10497679453565)⟩,⟨powerIntervalFromScaled (89114909988647399/200000000000000000:ℚ) (3053967974854,3059338480019), powerIntervalFromScaled (96172608333431431/200000000000000000:ℚ) (3415334679450,3420773944440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8443536519763,8450183367389), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8622516814554,8628462708515)⟩,⟨powerIntervalFromScaled (126499244889647399/200000000000000000:ℚ) (5106159266526,5111245550937), powerIntervalFromScaled (134807167542991431/200000000000000000:ℚ) (5605680092645,5610488247464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13799515825096,13820298338303)⟩,⟨powerIntervalFromScaled (22662532293887399/200000000000000000:ℚ) (409592954683,411536109323), powerIntervalFromScaled (32271557510631431/200000000000000000:ℚ) (688015637479,690748786544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10495308264592,10497679453565), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10616087972659,10619054218900)⟩,⟨powerIntervalFromScaled (227276817172732691/500000000000000000:ℚ) (3144692522336,3150085969353), powerIntervalFromScaled (490610748566611923/1000000000000000000:ℚ) (3517399241662,3522847392574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8622516814554,8628462708515), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8803506643842,8808726211928)⟩,⟨powerIntervalFromScaled (317793217521332691/500000000000000000:ℚ) (5142806012582,5147874269356), powerIntervalFromScaled (677889893570411923/1000000000000000000:ℚ) (5652773316682,5657551755476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13799515825096,13820298338303), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778)⟩,⟨powerIntervalFromScaled (55580391328832691/500000000000000000:ℚ) (398230560108,400136484404), powerIntervalFromScaled (160189992516211923/1000000000000000000:ℚ) (680721819264,683436782922)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10616087972659,10619054218900), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10737604155533,10741175599549)⟩,⟨powerIntervalFromScaled (464090026168343823/1000000000000000000:ℚ) (3241969217537,3247382957445), powerIntervalFromScaled (100182748937907551/200000000000000000:ℚ) (3626312783658,3631765580504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8803506643842,8808726211928), powerIntervalFromScaled (1630097441/1713164800:ℚ) (8986508922168,8990976563393)⟩,⟨powerIntervalFromScaled (639109929783943823/1000000000000000000:ℚ) (5184692759413,5189739937496), powerIntervalFromScaled (136434375514247551/200000000000000000:ℚ) (5705242353341,5709987000149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14264053841260,14287746330556)⟩,⟨powerIntervalFromScaled (109432953067643823/1000000000000000000:ℚ) (389181253706,391057182758), powerIntervalFromScaled (31889294594667551/200000000000000000:ℚ) (676090860290,678794217595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10737604155533,10741175599549), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10859857361783,10864044191371)⟩,⟨powerIntervalFromScaled (474186070618018409/1000000000000000000:ℚ) (3345977330881,3351407986897), powerIntervalFromScaled (255887076450814603/500000000000000000:ℚ) (3742257357978,3747709778457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (8986508922168,8990976563393), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9171526540348,9175216426556)⟩,⟨powerIntervalFromScaled (643068847099518409/1000000000000000000:ℚ) (5231884628191,5236907457878), powerIntervalFromScaled (343441838119064603/500000000000000000:ℚ) (5763156188837,5767862707928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14264053841260,14287746330556), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351)⟩,⟨powerIntervalFromScaled (108131337020018409/1000000000000000000:ℚ) (382408092632,384261366814), powerIntervalFromScaled (79564592164464603/500000000000000000:ℚ) (674117717507,676816115326)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10859857361783,10864044191371), powerIntervalFromScaled (53696513513/51394944000:ℚ) (10982848137481,10987660587548)⟩,⟨powerIntervalFromScaled (121211015647211261/250000000000000000:ℚ) (3456902784767,3462346206608), powerIntervalFromScaled (16349814096806817/31250000000000000:ℚ) (3865421115006,3870867310244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9171526540348,9175216426556), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9358562365891,9361448443333)⟩,⟨powerIntervalFromScaled (161866319252586261/250000000000000000:ℚ) (5284451125859,5289446092430), powerIntervalFromScaled (2703230989223899/3906250000000000:ℚ) (5826587886676,5831251657136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14736793833510,14763520715231)⟩,⟨powerIntervalFromScaled (26814512455136261/250000000000000000:ℚ) (377885088123,379723134664), powerIntervalFromScaled (4976251195013067/31250000000000000:ℚ) (674806882922,677507013928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (10982848137481,10987660587548), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11106577026228,11112025378606)⟩,⟨powerIntervalFromScaled (496066248920503591/1000000000000000000:ℚ) (3574937899729,3580389117886), powerIntervalFromScaled (66896934272866173/125000000000000000:ℚ) (3995998063945,4001431314277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9358562365891,9361448443333), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9547619243401,9549675234291)⟩,⟨powerIntervalFromScaled (652301263352003591/1000000000000000000:ℚ) (5342466163375,5347429480446), powerIntervalFromScaled (87200506417741173/125000000000000000:ℚ) (5895614588113,5900230678221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14736793833510,14763520715231), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849)⟩,⟨powerIntervalFromScaled (106815159996203591/1000000000000000000:ℚ) (375597794432,377428109746), powerIntervalFromScaled (19972613072503673/125000000000000000:ℚ) (678172598132,680881178606)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11106577026228,11112025378606), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11231044569175,11237139152443)⟩,⟨powerIntervalFromScaled (101570966100727973/200000000000000000:ℚ) (3700281139094,3705734319116), powerIntervalFromScaled (547720415921311513/1000000000000000000:ℚ) (4134187834219,4139600505070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9547619243401,9549675234291), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9738699994975,9739899399020)⟩,⟨powerIntervalFromScaled (131515761169187973/200000000000000000:ℚ) (5406008062315,5410935644926), powerIntervalFromScaled (703616194204011513/1000000000000000000:ℚ) (5970317503113,5974880644528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15217753316058,15247640543650)⟩,⟨powerIntervalFromScaled (21360938276587973/200000000000000000:ℚ) (375543783058,377373915560), powerIntervalFromScaled (160753613266811513/1000000000000000000:ℚ) (684238992740,686962740048)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11231044569175,11237139152443), powerIntervalFromScaled (108802188601/102789888000:ℚ) (11293555504420,11299977090910)⟩,⟨powerIntervalFromScaled (526514504591163449/1000000000000000000:ℚ) (3901469854061,3906913119200), powerIntervalFromScaled (547972204818587423/1000000000000000000:ℚ) (4136976717675,4142388901993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9738699994975,9739899399020), powerIntervalFromScaled (16999587599/17131648000:ℚ) (9835000199381,9835761303273)⟩,⟨powerIntervalFromScaled (672936083354863449/1000000000000000000:ℚ) (5592265074947,5597081587735), powerIntervalFromScaled (697206662238587423/1000000000000000000:ℚ) (5890687457133,5895306990483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15217753316058,15247640543650), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15339279512864,15369976685653)⟩,⟨powerIntervalFromScaled (119514545116863449/1000000000000000000:ℚ) (442903354703,444953001714), powerIntervalFromScaled (149301330130287423/1000000000000000000:ℚ) (613920483697,616463329449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (108802188601/102789888000:ℚ) (11293555504420,11299977090910), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11356251305050,11363002494354)⟩,⟨powerIntervalFromScaled (133231423689887087/250000000000000000:ℚ) (3971374110082,3976810291414), powerIntervalFromScaled (554579737144285803/1000000000000000000:ℚ) (4210377205449,4215775589383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16999587599/17131648000:ℚ) (9835000199381,9835761303273), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931807420584,9932123516490)⟩,⟨powerIntervalFromScaled (169003398136487087/250000000000000000:ℚ) (5629830870796,5634623859222), powerIntervalFromScaled (700435267648185803/1000000000000000000:ℚ) (5930756091938,5935347447542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15339279512864,15369976685653), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086)⟩,⟨powerIntervalFromScaled (29985588896587087/250000000000000000:ℚ) (445231544219,447288491820), powerIntervalFromScaled (150007336299885803/1000000000000000000:ℚ) (618184825220,620738969070)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11356251305050,11363002494354), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11419132038031,11426215435535)⟩,⟨powerIntervalFromScaled (539479820069056999/1000000000000000000:ℚ) (4043244199731,4048671198244), powerIntervalFromScaled (8770767354987153/15625000000000000:ℚ) (4285776428692,4291158663499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931807420584,9932123516490), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028986357875,10029122005187)⟩,⟨powerIntervalFromScaled (679189163103856999/1000000000000000000:ℚ) (5668677519787,5673445791530), powerIntervalFromScaled (5498230462232639/7812500000000000:ℚ) (5972276088822,5976837823322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15583877376568,15616218435571)⟩,⟨powerIntervalFromScaled (120479520065456999/1000000000000000000:ℚ) (448160348523,450226454402), powerIntervalFromScaled (2356596304543403/15625000000000000:ℚ) (623118125256,625685285078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11419132038031,11426215435535), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11482197770180,11489615987053)⟩,⟨powerIntervalFromScaled (546177138547972519/1000000000000000000:ℚ) (4117107160609,4122522750397), powerIntervalFromScaled (284110280847577983/500000000000000000:ℚ) (4363201171516,4368564779280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028986357875,10029122005187), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10126350145397,10126944298450)⟩,⟨powerIntervalFromScaled (682444307408272519/1000000000000000000:ℚ) (5708585776523,5713328245766), powerIntervalFromScaled (353617564855377983/500000000000000000:ℚ) (6015428188846,6019958685123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15583877376568,15616218435571), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15706949576816,15740124623819)⟩,⟨powerIntervalFromScaled (121126274871372519/1000000000000000000:ℚ) (451694780217,453771900299), powerIntervalFromScaled (75873013920727983/500000000000000000:ℚ) (628726664263,631308551167)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11482197770180,11489615987053), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11545448568166,11553204221349)⟩,⟨powerIntervalFromScaled (553017905800833479/1000000000000000000:ℚ) (4192990351188,4198392176635), powerIntervalFromScaled (143813581000841869/250000000000000000:ℚ) (4442678519066,4448020889975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10126350145397,10126944298450), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10224215195779,10225274644313)⟩,⟨powerIntervalFromScaled (685810863504433479/1000000000000000000:ℚ) (5749953620223,5754668907383), powerIntervalFromScaled (177709771620416869/250000000000000000:ℚ) (6060459487723,6064956896890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15706949576816,15740124623819), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15830537643488,15864554739635)⟩,⟨powerIntervalFromScaled (121882853972233479/1000000000000000000:ℚ) (455840591889,457930579045), powerIntervalFromScaled (38194785834941869/250000000000000000:ℚ) (635017361009,637615677850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11545448568166,11553204221349), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11608884498512,11616980210704)⟩,⟨powerIntervalFromScaled (280001187528061211/500000000000000000:ℚ) (4270921443429,4276307016393), powerIntervalFromScaled (116486125879686453/200000000000000000:ℚ) (4524235850522,4529554240156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10224215195779,10225274644313), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10322581824523,10324113385402)⟩,⟨powerIntervalFromScaled (344644528793161211/500000000000000000:ℚ) (5792793034591,5797479708411), powerIntervalFromScaled (142910793327426453/200000000000000000:ℚ) (6106988561940,6111451263291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15830537643488,15864554739635), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925)⟩,⟨powerIntervalFromScaled (61374744517011211/500000000000000000:ℚ) (460604271031,462708973751), powerIntervalFromScaled (30784344373246453/200000000000000000:ℚ) (641997766587,644614206445)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11608884498512,11616980210704), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11672505627594,11680944027244)⟩,⟨powerIntervalFromScaled (11342615944269343/20000000000000000:ℚ) (4350928415517,4356295112525), powerIntervalFromScaled (2358998830003479/4000000000000000:ℚ) (4607900832199,4613192358821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10322581824523,10324113385402), powerIntervalFromScaled (698613189/685265920:ℚ) (10421450345916,10423460863037)⟩,⟨powerIntervalFromScaled (13857582272683343/20000000000000000:ℚ) (5837116266224,5841772842061), powerIntervalFromScaled (2873519899599079/4000000000000000:ℚ) (6155027822140,6159454138665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16079262433564,16114987904702)⟩,⟨powerIntervalFromScaled (2474528189353343/20000000000000000:ℚ) (465993033244,468114294283), powerIntervalFromScaled (620695892945479/4000000000000000:ℚ) (649676057329,652312301965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11672505627594,11680944027244), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11736312021640,11745095742939)⟩,⟨powerIntervalFromScaled (114880684177747111/200000000000000000:ℚ) (4433039544691,4438384604145), powerIntervalFromScaled (119442357167717009/200000000000000000:ℚ) (4693701410754,4698963052620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10421450345916,10423460863037), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10520821073042,10523317417246)⟩,⟨powerIntervalFromScaled (139316250691607111/200000000000000000:ℚ) (5882935823181,5887560761279), powerIntervalFromScaled (144463462801277009/200000000000000000:ℚ) (6204589927770,6208978124485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16079262433564,16114987904702), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16204399683628,16240991527091)⟩,⟨powerIntervalFromScaled (24962768494707111/200000000000000000:ℚ) (472014813836,474154468803), powerIntervalFromScaled (31307221048317009/200000000000000000:ℚ) (658061026687,660718744963)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11736312021640,11745095742939), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11800303746737,11809435429599)⟩,⟨powerIntervalFromScaled (290910246229264149/500000000000000000:ℚ) (4517283400195,4522603919585), powerIntervalFromScaled (24192683595484589/40000000000000000:ℚ) (4781665806518,4786894399185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10520821073042,10523317417246), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10620694317790,10623683386776)⟩,⟨powerIntervalFromScaled (350197848370414149/500000000000000000:ℚ) (5930264473447,5934856177209), powerIntervalFromScaled (29054647389876589/40000000000000000:ℚ) (6255687785387,6260036067642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16204399683628,16240991527091), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16330053853446,16367520223336)⟩,⟨powerIntervalFromScaled (63006006542414149/500000000000000000:ℚ) (478678257891,480838133814), powerIntervalFromScaled (6320332947532589/40000000000000000:ℚ) (667162076141,669842922409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11800303746737,11809435429599), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11864480868823,11873963158884)⟩,⟨powerIntervalFromScaled (589382256102256567/1000000000000000000:ℚ) (4603688836345,4608981769465), powerIntervalFromScaled (612565843108283207/1000000000000000000:ℚ) (4871822506926,4877014740582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10620694317790,10623683386776), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10721070390863,10724559109100)⟩,⟨powerIntervalFromScaled (704322661080656567/1000000000000000000:ℚ) (5979115243292,5983672057552), powerIntervalFromScaled (730526786002983207/1000000000000000000:ℚ) (6308334546871,6312641058672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16330053853446,16367520223336), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806)⟩,⟨powerIntervalFromScaled (127321144210056567/1000000000000000000:ℚ) (485992708951,488174622777), powerIntervalFromScaled (159590832437383207/1000000000000000000:ℚ) (676989205236,679694817692)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11864480868823,11873963158884), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11928843453697,11938679002295)⟩,⟨powerIntervalFromScaled (597088953844541069/1000000000000000000:ℚ) (4692284985719,4697547139903), powerIntervalFromScaled (124091653397756073/200000000000000000:ℚ) (4964200260094,4969352676889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10721070390863,10724559109100), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10821949601793,10825944920432)⟩,⟨powerIntervalFromScaled (708362362030841069/1000000000000000000:ℚ) (6029501415526,6034021624814), powerIntervalFromScaled (146959862956956073/200000000000000000:ℚ) (6362543607551,6366806429872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16582913996676,16622153974000)⟩,⟨powerIntervalFromScaled (128741456674041069/1000000000000000000:ℚ) (493968196397,496173953462), powerIntervalFromScaled (32256766688156073/200000000000000000:ℚ) (687553000792,690284999805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11928843453697,11938679002295), powerIntervalFromScaled (55951172033/51394944000:ℚ) (11993391567011,12003583031184)⟩,⟨powerIntervalFromScaled (604940825594470563/1000000000000000000:ℚ) (4783101252465,4788329285830), powerIntervalFromScaled (314247290537849343/500000000000000000:ℚ) (5058828068484,5063937059879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10821949601793,10825944920432), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10923332258942,10927841155734)⟩,⟨powerIntervalFromScaled (712515013139470563/1000000000000000000:ℚ) (6081436527658,6085918354462), powerIntervalFromScaled (369591983133049343/500000000000000000:ℚ) (6418328604244,6422545753335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16582913996676,16622153974000), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16710120490236,16750259594553)⟩,⟨powerIntervalFromScaled (130273169257570563/1000000000000000000:ℚ) (502615421682,504846814120), powerIntervalFromScaled (81543763388899343/500000000000000000:ℚ) (698864625402,701624611795)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (11993391567011,12003583031184), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12058125274276,12068675316746)⟩,⟨powerIntervalFromScaled (612938109185758241/1000000000000000000:ℚ) (4876167305757,4881357724450), powerIntervalFromScaled (318337501506935213/500000000000000000:ℚ) (5155735182737,5160796986858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10923332258942,10927841155734), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11025218669518,11030248148726)⟩,⟨powerIntervalFromScaled (716780825987758241/1000000000000000000:ℚ) (6134934369968,6139375972995), powerIntervalFromScaled (371840466910385213/500000000000000000:ℚ) (6475703413244,6479872838946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16710120490236,16750259594553), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16837844943860,16878891421242)⟩,⟨powerIntervalFromScaled (131916498736158241/1000000000000000000:ℚ) (511945743529,514204548633), powerIntervalFromScaled (82501055345685213/500000000000000000:ℚ) (710935805289,713725358595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12058125274276,12068675316746), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12123044640862,12133955930025)⟩,⟨powerIntervalFromScaled (12421620808285153/20000000000000000:ℚ) (4971513073361,4976662228827), powerIntervalFromScaled (322499874289774693/500000000000000000:ℚ) (5254951095597,5259961794610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11025218669518,11030248148726), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11127609139584,11133166231898)⟩,⟨powerIntervalFromScaled (14423200204539153/20000000000000000:ℚ) (6190008983484,6194408455920), powerIntervalFromScaled (374145204527674693/500000000000000000:ℚ) (6534682148207,6538801732257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16837844943860,16878891421242), powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993)⟩,⟨powerIntervalFromScaled (2673433198349153/20000000000000000:ℚ) (521971162223,524259140760), powerIntervalFromScaled (83513890810574693/500000000000000000:ℚ) (723778817582,726599494266)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12123044640862,12133955930025), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12188149731996,12199424941915)⟩,⟨powerIntervalFromScaled (629369853074963693/1000000000000000000:ℚ) (5069168735347,5074272821603), powerIntervalFromScaled (653469031714128843/1000000000000000000:ℚ) (5356505535976,5361461053466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11127609139584,11133166231898), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11230503974063,11236595736520)⟩,⟨powerIntervalFromScaled (725652773614463693/1000000000000000000:ℚ) (6246674657888,6251030025654), powerIntervalFromScaled (753012581841928843/1000000000000000000:ℚ) (6595279157982,6599346712325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17094848762844,17137734815883)⟩,⟨powerIntervalFromScaled (135538865678163693/1000000000000000000:ℚ) (532704303144,535023197616), powerIntervalFromScaled (169164734237228843/1000000000000000000:ℚ) (737406477131,740259808775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12188149731996,12199424941915), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12253440612768,12265082423157)⟩,⟨powerIntervalFromScaled (637804778998398709/1000000000000000000:ℚ) (5169164717938,5174219768861), powerIntervalFromScaled (662083064557833943/1000000000000000000:ℚ) (5460428463166,5465324561531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11230503974063,11236595736520), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11333903476752,11340536992648)⟩,⟨powerIntervalFromScaled (730259322049298709/1000000000000000000:ℚ) (6304945929349,6309255149352), powerIntervalFromScaled (757847640351133943/1000000000000000000:ℚ) (6657509024401,6661522289493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17094848762844,17137734815883), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17224128642014,17267946943149)⟩,⟨powerIntervalFromScaled (137518326999198709/1000000000000000000:ℚ) (544158399655,546509932508), powerIntervalFromScaled (171413161473033943/1000000000000000000:ℚ) (751832122922,754719614379)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12253440612768,12265082423157), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12318917348124,12330928444343)⟩,⟨powerIntervalFromScaled (40399128005330227/62500000000000000:ℚ) (5271531687484,5276533574111), powerIntervalFromScaled (670842057480922559/1000000000000000000:ℚ) (5566750061152,5571582339014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11333903476752,11340536992648), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11437807950327,11444990329137)⟩,⟨powerIntervalFromScaled (45936241225367727/62500000000000000:ℚ) (6364837578267,6369098536658), powerIntervalFromScaled (762795771082522559/1000000000000000000:ℚ) (6721386559976,6725343203096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17224128642014,17267946943149), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17353927508877,17398686395192)⟩,⟨powerIntervalFromScaled (8725640812523977/62500000000000000:ℚ) (556347275470,558733147256), powerIntervalFromScaled (173773254556322559/1000000000000000000:ℚ) (767069604155,769992731672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12318917348124,12330928444343), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12384580002874,12396963075915)⟩,⟨powerIntervalFromScaled (32755694417029073/50000000000000000:ℚ) (5376300544583,5381244972423), powerIntervalFromScaled (169936554778792807/250000000000000000:ℚ) (5675500733080,5680264622700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11437807950327,11444990329137), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11542217696356,11549956073651)⟩,⟨powerIntervalFromScaled (36990729428349073/50000000000000000:ℚ) (6426364626966,6430575137389), powerIntervalFromScaled (191964289723717807/250000000000000000:ℚ) (6786926805565,6790824419119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17353927508877,17398686395192), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581)⟩,⟨powerIntervalFromScaled (7090742548699073/50000000000000000:ℚ) (569285326635,571707214126), powerIntervalFromScaled (44061300759967807/250000000000000000:ℚ) (783133266090,786093475397)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12384580002874,12396963075915), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12450428641688,12463186388167)⟩,⟨powerIntervalFromScaled (331994262953507593/500000000000000000:ℚ) (5483502418340,5488384924699), powerIntervalFromScaled (344397878192043313/500000000000000000:ℚ) (5786711095840,5791401860558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11542217696356,11549956073651), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11647133015301,11655434552669)⟩,⟨powerIntervalFromScaled (372381854728407593/500000000000000000:ℚ) (6489542337330,6493700139176), powerIntervalFromScaled (386515993517943313/500000000000000000:ℚ) (6854145027988,6857981127817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17615083224778,17661748383063)⟩,⟨powerIntervalFromScaled (72066163208707593/500000000000000000:ℚ) (582987503226,585447057480), powerIntervalFromScaled (89414597415793313/500000000000000000:ℚ) (800037935709,803036640080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12450428641688,12463186388167), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12516463329099,12529598451245)⟩,⟨powerIntervalFromScaled (336505092548321559/500000000000000000:ℚ) (5593168660746,5597984612067), powerIntervalFromScaled (697990874532287201/1000000000000000000:ℚ) (5900411974787,5905024706467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11647133015301,11655434552669), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11752554206537,11761426091497)⟩,⟨powerIntervalFromScaled (374913710535721559/500000000000000000:ℚ) (6554386208361,6558488965016), powerIntervalFromScaled (778320437170987201/1000000000000000000:ℚ) (6923056717590,6926828741279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17615083224778,17661748383063), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17746440581451,17794071471562)⟩,⟨powerIntervalFromScaled (73281441532471559/500000000000000000:ℚ) (597469290880,599968135262), powerIntervalFromScaled (181525416223287201/1000000000000000000:ℚ) (817798907268,820837485555)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12516463329099,12529598451245), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12582684129502,12596199335146)⟩,⟨powerIntervalFromScaled (170544772105774511/250000000000000000:ℚ) (5705330841224,5710075430438), powerIntervalFromScaled (28293271086171903/40000000000000000:ℚ) (6016634398593,6021164015084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11752554206537,11761426091497), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11858481568349,11867931014277)⟩,⟨powerIntervalFromScaled (188751480127499511/250000000000000000:ℚ) (6620911973707,6624957270803), powerIntervalFromScaled (31348907576419903/40000000000000000:ℚ) (6993677585764,6997382890951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17746440581451,17794071471562), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17878317941098,17926922990190)⟩,⟨powerIntervalFromScaled (37276680729674511/250000000000000000:ℚ) (612746692255,615286420414), powerIntervalFromScaled (7373362076763903/40000000000000000:ℚ) (836431927811,839511722447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12582684129502,12596199335146), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12649091107156,12662989109721)⟩,⟨powerIntervalFromScaled (691495456631622093/1000000000000000000:ℚ) (5820020741278,5824688985173), powerIntervalFromScaled (89602333277826907/125000000000000000:ℚ) (6135409594220,6139850836834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11858481568349,11867931014277), powerIntervalFromScaled (232871063/214145600:ℚ) (11964915397950,11974949643994)⟩,⟨powerIntervalFromScaled (760299403204322093/1000000000000000000:ℚ) (6689135599128,6693120942798), powerIntervalFromScaled (98654865292239407/125000000000000000:ℚ) (7066023562450,7069659425132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17878317941098,17926922990190), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249)⟩,⟨powerIntervalFromScaled (151764046278822093/1000000000000000000:ℚ) (628836208515,631418382322), powerIntervalFromScaled (23406910632876907/125000000000000000:ℚ) (855953182685,859075497668)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12649091107156,12662989109721), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12715684326184,12729967844677)⟩,⟨powerIntervalFromScaled (350479754364488029/500000000000000000:ℚ) (5937270349301,5941857085898), powerIntervalFromScaled (363225871057287599/500000000000000000:ℚ) (6256768982029,6261116413029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11964915397950,11974949643994), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12071855991483,12082482302488)⟩,⟨powerIntervalFromScaled (382854031473938029/500000000000000000:ℚ) (6759073279928,6762996095051), powerIntervalFromScaled (397434656517587599/500000000000000000:ℚ) (7140110793575,7143674406426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18143633676280,18194212414237)⟩,⟨powerIntervalFromScaled (77267525886488029/500000000000000000:ℚ) (645754820925,648380968372), powerIntervalFromScaled (95144648632687599/500000000000000000:ℚ) (876379281128,879545379975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12715684326184,12729967844677), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12782463850573,12797135609572)⟩,⟨powerIntervalFromScaled (35528573100640413/50000000000000000:ℚ) (6057111855508,6061611741461), powerIntervalFromScaled (73623120363952713/100000000000000000:ℚ) (6380744171012,6384992171117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12071855991483,12082482302488), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12179303644034,12190529310459)⟩,⟨powerIntervalFromScaled (38561604596205413/50000000000000000:ℚ) (6830741438338,6834599066794), powerIntervalFromScaled (80061403710962713/100000000000000000:ℚ) (7215955638499,7219444109175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18143633676280,18194212414237), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18277072553433,18328650865852)⟩,⟨powerIntervalFromScaled (7870996819240413/50000000000000000:ℚ) (663519972631,666191585692), powerIntervalFromScaled (19343626862992713/100000000000000000:ℚ) (897727241978,900938345661)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12782463850573,12797135609572), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12849429744177,12864492473822)⟩,⟨powerIntervalFromScaled (360165766049573399/500000000000000000:ℚ) (6179577646995,6183985154996), powerIntervalFromScaled (186539312016023953/250000000000000000:ℚ) (6507366954145,6511509720051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12179303644034,12190529310459), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12287258649636,12299090987481)⟩,⟨powerIntervalFromScaled (388435840366623399/500000000000000000:ℚ) (6904156720864,6907946419788), powerIntervalFromScaled (201618317179498953/250000000000000000:ℚ) (7293574667396,7296985016853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18277072553433,18328650865852), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18411032436808,18463618839999)⟩,⟨powerIntervalFromScaled (80209447740723399/500000000000000000:ℚ) (682149550689,684868083154), powerIntervalFromScaled (49174094444523953/250000000000000000:ℚ) (920014479527,923271764386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12849429744177,12864492473822), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12916582070713,12932038506698)⟩,⟨powerIntervalFromScaled (730239932951117337/1000000000000000000:ℚ) (6304700302946,6309009719151), powerIntervalFromScaled (47264379446106571/62500000000000000:ℚ) (6636669303871,6640700845781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12287258649636,12299090987481), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12395721301280,12408167652005)⟩,⟨powerIntervalFromScaled (782627018420417337/1000000000000000000:ℚ) (6979335995625,6983054935657), powerIntervalFromScaled (50777948786987821/62500000000000000:ℚ) (7372984658644,7376313819455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18411032436808,18463618839999), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795)⟩,⟨powerIntervalFromScaled (163532122841417337/1000000000000000000:ℚ) (701661868423,704428733694), powerIntervalFromScaled (12504362617162821/62500000000000000:ℚ) (943258789585,946563385226)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12916582070713,12932038506698), powerIntervalFromScaled (116129828791/102789888000:ℚ) (12983920893768,12999773777327)⟩,⟨powerIntervalFromScaled (740296876904892747/1000000000000000000:ℚ) (6432512589951,6436718011416), powerIntervalFromScaled (766449867117223461/1000000000000000000:ℚ) (6768683367702,6772597506879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12395721301280,12408167652005), powerIntervalFromScaled (11410682087/10278988800:ℚ) (12504691890920,12517759621370)⟩,⟨powerIntervalFromScaled (788498292500592747/1000000000000000000:ℚ) (7056296349627,7059941613170), powerIntervalFromScaled (818535944060523461/1000000000000000000:ℚ) (7454202596177,7457447410849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795), powerIntervalFromScaled (68823638339/51394944000:ℚ) (18680516217366,18735144439571)⟩,⟨powerIntervalFromScaled (166759810680492747/1000000000000000000:ℚ) (722075648127,724892216993), powerIntervalFromScaled (203556716651223461/1000000000000000000:ℚ) (967478335776,970831322952)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (116129828791/102789888000:ℚ) (12983920893768,12999773777327), powerIntervalFromScaled (58205830553/51394944000:ℚ) (13051446276793,13067698354694)⟩,⟨powerIntervalFromScaled (750502574696557663/1000000000000000000:ℚ) (6563047457464,6567142789602), powerIntervalFromScaled (388408414395367243/500000000000000000:ℚ) (6903441463936,6907231830265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/10278988800:ℚ) (12504691890920,12517759621370), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12614170709486,12627867211813)⟩,⟨powerIntervalFromScaled (794485688984657663/1000000000000000000:ℚ) (7135055086049,7138623665523), powerIntervalFromScaled (412369864537767243/500000000000000000:ℚ) (7537245666837,7540402886132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68823638339/51394944000:ℚ) (18680516217366,18735144439571), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18816040610304,18871702604881)⟩,⟨powerIntervalFromScaled (170102149677857663/1000000000000000000:ℚ) (743410004194,746277602581), powerIntervalFromScaled (103578648215467243/500000000000000000:ℚ) (992691636101,996094044578)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (13051446276793,13067698354694), powerIntervalFromScaled (116693493421/102789888000:ℚ) (13119158283108,13135812307642)⟩,⟨powerIntervalFromScaled (760857235487143203/1000000000000000000:ℚ) (6696338033375,6700316987423), powerIntervalFromScaled (787331147501480433/1000000000000000000:ℚ) (7040976077506,7044636107069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12614170709486,12627867211813), powerIntervalFromScaled (57519152561/51394944000:ℚ) (12724158046886,12738490738475)⟩,⟨powerIntervalFromScaled (800589392403843203/1000000000000000000:ℚ) (7215629721477,7219118517583), powerIntervalFromScaled (831058704232180433/1000000000000000000:ℚ) (7622131257694,7625197538951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18816040610304,18871702604881), powerIntervalFromScaled (4619292031/3426329600:ℚ) (18952087000983,19008791372503)⟩,⟨powerIntervalFromScaled (173559329001043203/1000000000000000000:ℚ) (765684426684,768604333377), powerIntervalFromScaled (210871714150380433/1000000000000000000:ℚ) (1018917549786,1022370356195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (116693493421/102789888000:ℚ) (13119158283108,13135812307642), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13187056975903,13204115704872)⟩,⟨powerIntervalFromScaled (771361066887999993/1000000000000000000:ℚ) (6832417619717,6836273710218), powerIntervalFromScaled (398996506584901539/500000000000000000:ℚ) (7181319855917,7184842788592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57519152561/51394944000:ℚ) (12724158046886,12738490738475), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12834654192017,12849630515408)⟩,⟨powerIntervalFromScaled (806809585834399993/1000000000000000000:ℚ) (7298037983154,7301443803129), powerIntervalFromScaled (418746518396001539/500000000000000000:ℚ) (7708876953365,7711848858830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4619292031/3426329600:ℚ) (18952087000983,19008791372503), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447)⟩,⟨powerIntervalFromScaled (177131536330499993/1000000000000000000:ℚ) (788918765364,791892209719), powerIntervalFromScaled (107350070691151539/500000000000000000:ℚ) (1046175264448,1049679390131)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13187056975903,13204115704872), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13323414673026,13341291106277)⟩,⟨powerIntervalFromScaled (9689325323148363/12500000000000000:ℚ) (6881665883420,6885476515938), powerIntervalFromScaled (826568682316508747/1000000000000000000:ℚ) (7561783663783,7564914740145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12834654192017,12849630515408), powerIntervalFromScaled (232871063/205579776:ℚ) (13057174056047,13073460070922)⟩,⟨powerIntervalFromScaled (10024114117342113/12500000000000000:ℚ) (7233354040141,7236825106810), powerIntervalFromScaled (861808960705108747/1000000000000000000:ℚ) (8039503566118,8042102656635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19363360616737,19423243965523)⟩,⟨powerIntervalFromScaled (2086884249090863/12500000000000000:ℚ) (723289025180,726108521160), powerIntervalFromScaled (236408816358308747/1000000000000000000:ℚ) (1204989159578,1208772148156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13323414673026,13341291106277), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13460519871058,13479225105712)⟩,⟨powerIntervalFromScaled (398431726135924389/500000000000000000:ℚ) (7166409534188,7169947226329), powerIntervalFromScaled (6632543814756513/7812500000000000:ℚ) (7864319893028,7867119080528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13057174056047,13073460070922), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13281732592805,13299358369350)⟩,⟨powerIntervalFromScaled (407425062954024389/500000000000000000:ℚ) (7405003662163,7408299727996), powerIntervalFromScaled (27362177187085427/31250000000000000:ℚ) (8228834095029,8231210582583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19363360616737,19423243965523), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980)⟩,⟨powerIntervalFromScaled (87282801472524389/500000000000000000:ℚ) (772207034486,775142075213), powerIntervalFromScaled (7655344184929177/31250000000000000:ℚ) (1269563064638,1273450305400)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13460519871058,13479225105712), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13598373070824,13617918247753)⟩,⟨powerIntervalFromScaled (81918079420470381/100000000000000000:ℚ) (7462820825260,7466056612666), powerIntervalFromScaled (871956461981966801/1000000000000000000:ℚ) (8178782000925,8181217969441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13281732592805,13299358369350), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13508332077809,13527327884808)⟩,⟨powerIntervalFromScaled (82823983049920381/100000000000000000:ℚ) (7584226677152,7587333739418), powerIntervalFromScaled (889835189807266801/1000000000000000000:ℚ) (8426019556740,8428157356015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19919048254413,19983292027680)⟩,⟨powerIntervalFromScaled (18264341621200381/100000000000000000:ℚ) (825199910229,828254934237), powerIntervalFromScaled (253992698228966801/1000000000000000000:ℚ) (1338752552764,1342746093800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13598373070824,13617918247753), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (842099647888402929/1000000000000000000:ℚ) (7771173585472,7774076822710), powerIntervalFromScaled (447771346458912769/500000000000000000:ℚ) (8505438579089,8507478305862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13508332077809,13527327884808), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (842099647888402929/1000000000000000000:ℚ) (7771173585472,7774076822710), powerIntervalFromScaled (452273396109662769/500000000000000000:ℚ) (8631210525995,8633092699817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19919048254413,19983292027680), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (191185619703402929/1000000000000000000:ℚ) (882442945851,885621905531), powerIntervalFromScaled (131737587279462769/500000000000000000:ℚ) (1412723983561,1416825308549)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T21Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T21Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T21Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T21Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T21Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T21Pack4Fast.wy smallRowParametersB4T21Pack4Fast.wz smallRowParametersB4T21Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T22Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9072846273129/8000000000000:ℚ),(2619646273129/8000000000000:ℚ),(-24089/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4461894718863,4478674100745), powerIntervalFromScaled (28611583/66920500:ℚ) (1609210381616,1622941996762)⟩,⟨powerIntervalFromScaled (80460519080687231/500000000000000000:ℚ) (685284889059,688011243162), powerIntervalFromScaled (19360444202732657/20000000000000000:ℚ) (9534318984410,9534992487287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (85843723/377904000:ℚ) (413145636000,419314517858)⟩,⟨powerIntervalFromScaled (20657281799887231/500000000000000000:ℚ) (93201393961,93849124475), powerIntervalFromScaled (14164449599582657/20000000000000000:ℚ) (6027754452338,6032275941234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (31885837/160609200:ℚ) (309263677613,314304531103)⟩,⟨powerIntervalFromScaled (15463183880537231/500000000000000000:ℚ) (60936167787,61398296078), powerIntervalFromScaled (14164449599582657/20000000000000000:ℚ) (6027754452338,6032275941234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1609210381616,1622941996762), powerIntervalFromScaled (44982853/267682000:ℚ) (216107495736,219996389028)⟩,⟨powerIntervalFromScaled (108003052671713547/200000000000000000:ℚ) (4049133786237,4054559947900), powerIntervalFromScaled (517950708065459753/500000000000000000:ℚ) (10530361402156,10531168706976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (413145636000,419314517858), powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754)⟩,⟨powerIntervalFromScaled (103679641241913547/200000000000000000:ℚ) (3813543216869,3818992753683), powerIntervalFromScaled (457769334120259753/500000000000000000:ℚ) (8785542898207,8787228040973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (309263677613,314304531103), powerIntervalFromScaled (12240313/200761500:ℚ) (24433798991,25126955805)⟩,⟨powerIntervalFromScaled (103178363640893547/200000000000000000:ℚ) (3786519936744,3791970801014), powerIntervalFromScaled (452518834782509753/500000000000000000:ℚ) (8638084131343,8639957616187)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (216107495736,219996389028), powerIntervalFromScaled (20502227/535364000:ℚ) (8990348523,9288487682)⟩,⟨powerIntervalFromScaled (436369482893636957/500000000000000000:ℚ) (8189553774152,8191976979872), powerIntervalFromScaled (253201073475961227/250000000000000000:ℚ) (10188155143316,10188436877317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754), powerIntervalFromScaled (1530954473/12848736000:ℚ) (103185582641,105404220800)⟩,⟨powerIntervalFromScaled (430649754427486957/500000000000000000:ℚ) (8032531247081,8035138410213), powerIntervalFromScaled (247699672664136227/250000000000000000:ℚ) (9865280859269,9865479065344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (24433798991,25126955805), powerIntervalFromScaled (306312941/1606092000:ℚ) (283693308011,288433129555)⟩,⟨powerIntervalFromScaled (421498308989736957/500000000000000000:ℚ) (7783322151248,7786211911101), powerIntervalFromScaled (247090318775486227/250000000000000000:ℚ) (9829691540185,9829941654328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (8990348523,9288487682), powerIntervalFromScaled (12240313/133841000:ℚ) (58423450611,59837738329)⟩,⟨powerIntervalFromScaled (61466978982361841/62500000000000000:ℚ) (9758420735918,9758774226920), powerIntervalFromScaled (1071370792215450551/1000000000000000000:ℚ) (11062805882022,11064463598349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (103185582641,105404220800), powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984)⟩,⟨powerIntervalFromScaled (59033352453268091/62500000000000000:ℚ) (9196801003396,9197941708864), powerIntervalFromScaled (1060123385183150551/1000000000000000000:ℚ) (10893065020457,10894447405269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (283693308011,288433129555), powerIntervalFromScaled (257351689/803046000:ℚ) (865847065289,875756407014)⟩,⟨powerIntervalFromScaled (56367487303080591/62500000000000000:ℚ) (8593895876299,8595825078392), powerIntervalFromScaled (1042072612646150551/1000000000000000000:ℚ) (10622399354592,10623350856363)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (58423450611,59837738329), powerIntervalFromScaled (265308487/2141456000:ℚ) (112212250619,114580273127)⟩,⟨powerIntervalFromScaled (529092381522848207/500000000000000000:ℚ) (10863892486816,10865227945818), powerIntervalFromScaled (43155451636048969/40000000000000000:ℚ) (11176689804545,11178534421430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984), powerIntervalFromScaled (265487967/1007744000:ℚ) (568189802025,575819659604)⟩,⟨powerIntervalFromScaled (506030412198998207/500000000000000000:ℚ) (10177199670800,10177464858155), powerIntervalFromScaled (41618138773756969/40000000000000000:ℚ) (10598226662310,10599140177287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (865847065289,875756407014), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1065293765053,1076447326336)⟩,⟨powerIntervalFromScaled (480999028862398207/500000000000000000:ℚ) (9447386207222,9448181760479), powerIntervalFromScaled (39925757177336969/40000000000000000:ℚ) (9972777881585,9972818149826)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (265308487/2141456000:ℚ) (112212250619,114580273127), powerIntervalFromScaled (167385983/1070728000:ℚ) (185006012898,188471394717)⟩,⟨powerIntervalFromScaled (532611785812016341/500000000000000000:ℚ) (10969931508445,10971438092812), powerIntervalFromScaled (1085626779811997189/1000000000000000000:ℚ) (11279144262645,11281158496523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (568189802025,575819659604), powerIntervalFromScaled (7511550001/25697472000:ℚ) (710483826525,719276389185)⟩,⟨powerIntervalFromScaled (506071536088616341/500000000000000000:ℚ) (10178411457449,10178678474169), powerIntervalFromScaled (1040029024671397189/1000000000000000000:ℚ) (10591892889010,10592796464154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1065293765053,1076447326336), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1286991029319,1299322709143)⟩,⟨powerIntervalFromScaled (477069220090716341/500000000000000000:ℚ) (9334348396894,9335300879767), powerIntervalFromScaled (990318628368597189/1000000000000000000:ℚ) (9858268109805,9858476559227)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (185006012898,188471394717), powerIntervalFromScaled (80847089/428291200:ℚ) (277484837777,282149967898)⟩,⟨powerIntervalFromScaled (534056187436338609/500000000000000000:ℚ) (11013545605705,11015123017212), powerIntervalFromScaled (544174577696604613/500000000000000000:ℚ) (11320608035911,11322691308324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (710483826525,719276389185), powerIntervalFromScaled (16506313687/51394944000:ℚ) (869899034055,879835642878)⟩,⟨powerIntervalFromScaled (504171903687338609/500000000000000000:ℚ) (10122483337932,10122666146888), powerIntervalFromScaled (517900687015254613/500000000000000000:ℚ) (10528871458002,10529676438311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1286991029319,1299322709143), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1531234613930,1544657656392)⟩,⟨powerIntervalFromScaled (470930803011638609/500000000000000000:ℚ) (9158651420427,9159843793423), powerIntervalFromScaled (489075326875554613/500000000000000000:ℚ) (9681049816517,9681514660691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (277484837777,282149967898), powerIntervalFromScaled (118424731/535364000:ℚ) (390216358648,396148065517)⟩,⟨powerIntervalFromScaled (533422240091289299/500000000000000000:ℚ) (10994396629787,10995942912640), powerIntervalFromScaled (543521403429760807/500000000000000000:ℚ) (11300705363573,11302755469173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (869899034055,879835642878), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691)⟩,⟨powerIntervalFromScaled (500343411232589299/500000000000000000:ℚ) (10010064354831,10010079292418), powerIntervalFromScaled (513900693615860807/500000000000000000:ℚ) (10409943253242,10410563704019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1531234613930,1544657656392), powerIntervalFromScaled (144618763/321218400:ℚ) (1798299775475,1812707984804)⟩,⟨powerIntervalFromScaled (462594244126939299/500000000000000000:ℚ) (8921747945666,8923255865769), powerIntervalFromScaled (480833914622110807/500000000000000000:ℚ) (9442628112980,9443430312369)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (390216358648,396148065517), powerIntervalFromScaled (306312941/1070728000:ℚ) (678336675153,686879312651)⟩,⟨powerIntervalFromScaled (1045832330069171281/1000000000000000000:ℚ) (10678596719314,10679636849427), powerIntervalFromScaled (1085762122190228511/1000000000000000000:ℚ) (11281204484984,11283222143859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691), powerIntervalFromScaled (10477977371/25697472000:ℚ) (1453222681218,1466318442679)⟩,⟨powerIntervalFromScaled (967888417066371281/1000000000000000000:ℚ) (9532385503780,9533061733980), powerIntervalFromScaled (1020115832665628511/1000000000000000000:ℚ) (10296094163357,10296539856311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1798299775475,1812707984804), powerIntervalFromScaled (1654578067/3212184000:ℚ) (2401909966943,2417897330763)⟩,⟨powerIntervalFromScaled (872730528257971281/1000000000000000000:ℚ) (8189437600923,8191860944402), powerIntervalFromScaled (944953780507528511/1000000000000000000:ℚ) (9202804104982,9203936658865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (678336675153,686879312651), powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952)⟩,⟨powerIntervalFromScaled (31822749418038901/31250000000000000:ℚ) (10269667069816,10270072464018), powerIntervalFromScaled (529928166242462769/500000000000000000:ℚ) (10889044916338,10890420827663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10477977371/25697472000:ℚ) (1453222681218,1466318442679), powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048)⟩,⟨powerIntervalFromScaled (29063882823988901/31250000000000000:ℚ) (8990537856129,8991955098432), powerIntervalFromScaled (491183865939212769/500000000000000000:ℚ) (9742352733638,9742729424796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/3212184000:ℚ) (2401909966943,2417897330763), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (25407433092195151/31250000000000000:ℚ) (7380851291567,7384172340425), powerIntervalFromScaled (443749501652962769/500000000000000000:ℚ) (8393580392061,8395757931659)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952), powerIntervalFromScaled (10212974/16730125:ℚ) (3460620985028,3477743171752)⟩,⟨powerIntervalFromScaled (974894603531/1250000000000:ℚ) (6943886788531,6947639243540), powerIntervalFromScaled (540235584969151793/500000000000000000:ℚ) (11200753041108,11202637370614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339)⟩,⟨powerIntervalFromScaled (6667644039661/10000000000000:ℚ) (5517171976091,5522034391242), powerIntervalFromScaled (496281163810851793/500000000000000000:ℚ) (9891057696092,9891218187274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (674132563/803046000:ℚ) (6864525097300,6876547517645)⟩,⟨powerIntervalFromScaled (880070496471/2000000000000:ℚ) (2998422473660,3003776969306), powerIntervalFromScaled (437883141752751793/500000000000000000:ℚ) (8231269650142,8233643231814)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3460620985028,3477743171752), powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441)⟩,⟨powerIntervalFromScaled (442735913008649449/1000000000000000000:ℚ) (3025462901234,3030825379283), powerIntervalFromScaled (518738985281113043/500000000000000000:ℚ) (10553850133237,10554694124953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002)⟩,⟨powerIntervalFromScaled (334272004052549449/1000000000000000000:ℚ) (2003165490954,2007942029190), powerIntervalFromScaled (462139830487563043/500000000000000000:ℚ) (8908891608522,8910416388808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6864525097300,6876547517645), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (348543779667513043/500000000000000000:ℚ) (5889210984705,5893831548675)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441), powerIntervalFromScaled (151167271/133841000:ℚ) (12975939266104,12991745073063)⟩,⟨powerIntervalFromScaled (41299138119490247/500000000000000000:ℚ) (257562515977,258962308562), powerIntervalFromScaled (199161324015746453/200000000000000000:ℚ) (9938531296257,9938622067516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061)⟩,⟨powerIntervalFromScaled (5384345569590247/500000000000000000:ℚ) (12960235227,13088499508), powerIntervalFromScaled (177390420430026453/200000000000000000:ℚ) (8385992143365,8388178952375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (275225038268209753/500000000000000000:ℚ) (4164454233717,4169861475899)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12975939266104,12991745073063), powerIntervalFromScaled (674132563/535364000:ℚ) (16375921308443,16413708041433)⟩,⟨powerIntervalFromScaled (1877087915891343/20000000000000000:ℚ) (310665641722,312267318304), powerIntervalFromScaled (84686644070301907/125000000000000000:ℚ) (5647919694339,5652701222716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376)⟩,⟨powerIntervalFromScaled (1069565756005343/20000000000000000:ℚ) (136103067019,136972108933), powerIntervalFromScaled (75761707048539407/125000000000000000:ℚ) (4796481723017,4801704512193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23415709025314,23508990603833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12313477208908657/20000000000000000:ℚ) (4908134664937,4913311553918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16375921308443,16413708041433), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (308893934577962769/500000000000000000:ℚ) (4932882457385,4938048660416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288847175711062769/500000000000000000:ℚ) (4470355928864,4475690407970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23415709025314,23508990603833), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (43095451265587231/500000000000000000:ℚ) (274165938024,275630459434), powerIntervalFromScaled (419898987517261971/500000000000000000:ℚ) (7740027388491,7742965050243)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T22Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T22Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4461894718863,4478674100745), powerIntervalFromScaled (829583349/1070728000:ℚ) (5777485489768,5792246752661)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (289612337633162769/500000000000000000:ℚ) (4487742413861,4493071805597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3036019516667,3052899057459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6670997416106657/20000000000000000:ℚ) (1996819043455,2001589856864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (322836769/535364000:ℚ) (3370681599601,3387773698405)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (169388684920362769/500000000000000000:ℚ) (2042905228773,2047716940301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5777485489768,5792246752661), powerIntervalFromScaled (461763727/535364000:ℚ) (7276238044723,7287007092334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147929333738959753/500000000000000000:ℚ) (1674663004468,1679101668288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3036019516667,3052899057459), powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141)⟩,⟨powerIntervalFromScaled (13067563514173547/200000000000000000:ℚ) (182601034360,183686992096), powerIntervalFromScaled (285002632394009753/500000000000000000:ℚ) (4383323978167,4388682410147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3370681599601,3387773698405), powerIntervalFromScaled (120138137/160609200:ℚ) (5356825747003,5372400917878)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268269528247309753/500000000000000000:ℚ) (4010946117507,4016377478855)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7276238044723,7287007092334), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7679899778031,7689335007115)⟩,⟨powerIntervalFromScaled (51453215111736957/500000000000000000:ℚ) (355604339225,357366179504), powerIntervalFromScaled (209391723468936511/1000000000000000000:ℚ) (1008441876916,1011874674013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4932578284603,4948818765720)⟩,⟨powerIntervalFromScaled (188479027181486957/500000000000000000:ℚ) (2389456423371,2394528533957), powerIntervalFromScaled (485621903757436511/1000000000000000000:ℚ) (3465043350708,3470487499627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5356825747003,5372400917878), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5930525266138,5944954583094)⟩,⟨powerIntervalFromScaled (138672236312786957/500000000000000000:ℚ) (1523169589376,1527421235576), powerIntervalFromScaled (401332953240936511/1000000000000000000:ℚ) (2619550045027,2624753107223)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7679899778031,7689335007115), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8095240245593,8103200415914)⟩,⟨powerIntervalFromScaled (62556344015575717/500000000000000000:ℚ) (473674012303,475818715282), powerIntervalFromScaled (55703669299486227/250000000000000000:ℚ) (1104700712372,1108311499763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4932578284603,4948818765720), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884)⟩,⟨powerIntervalFromScaled (198381957117075717/500000000000000000:ℚ) (2575908158142,2581088768641), powerIntervalFromScaled (124386706635186227/250000000000000000:ℚ) (3590604633553,3596056448314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5930525266138,5944954583094), powerIntervalFromScaled (878544601/1070728000:ℚ) (6535547973500,6548489874842)⟩,⟨powerIntervalFromScaled (140291871069175717/500000000000000000:ℚ) (1549343751309,1553629247171), powerIntervalFromScaled (99438032096811227/250000000000000000:ℚ) (2585327437971,2590512986346)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8095240245593,8103200415914), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8307303476163,8314472100722)⟩,⟨powerIntervalFromScaled (9875514217405591/62500000000000000:ℚ) (667161480086,669842324844), powerIntervalFromScaled (2557946715807117/12500000000000000:ℚ) (975012558765,978380415014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5597924660526,5613051364759)⟩,⟨powerIntervalFromScaled (26759393817174341/62500000000000000:ℚ) (2880348057179,2885663419546), powerIntervalFromScaled (5963074246734617/12500000000000000:ℚ) (3375628862577,3381063457181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6535547973500,6548489874842), powerIntervalFromScaled (431016251/513949440:ℚ) (6849872422971,6861937379611)⟩,⟨powerIntervalFromScaled (18953856224349341/62500000000000000:ℚ) (1736505805680,1741014861630), powerIntervalFromScaled (4507562055923367/12500000000000000:ℚ) (2238912748933,2243881585854)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8307303476163,8314472100722), powerIntervalFromScaled (15809824419/17131648000:ℚ) (8414435664710,8421194830564)⟩,⟨powerIntervalFromScaled (170821460821611193/1000000000000000000:ℚ) (748027216222,750905737920), powerIntervalFromScaled (38847019463029861/200000000000000000:ℚ) (903172200262,906394661435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5597924660526,5613051364759), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5713200870268,5728095984332)⟩,⟨powerIntervalFromScaled (440131345444811193/1000000000000000000:ℚ) (2999383320502,3004738105964), powerIntervalFromScaled (93034595775769861/200000000000000000:ℚ) (3253075498048,3258491277314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6849872422971,6861937379611), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7009999325230,7021591618964)⟩,⟨powerIntervalFromScaled (310781781981611193/1000000000000000000:ℚ) (1800052823939,1804630809961), powerIntervalFromScaled (67995640526869861/200000000000000000:ℚ) (2053539103537,2058360031711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (15809824419/17131648000:ℚ) (8414435664710,8421194830564), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8522302445105,8528642959752)⟩,⟨powerIntervalFromScaled (170950025016983643/1000000000000000000:ℚ) (748853420104,751733891948), powerIntervalFromScaled (193751642428300251/1000000000000000000:ℚ) (899875633044,903091223836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5713200870268,5728095984332), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346)⟩,⟨powerIntervalFromScaled (439375839157583643/1000000000000000000:ℚ) (2991831887686,2997184383133), powerIntervalFromScaled (463875121872500251/1000000000000000000:ℚ) (3239766693638,3245180022422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7009999325230,7021591618964), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7172106943258,7183203449966)⟩,⟨powerIntervalFromScaled (305493975995583643/1000000000000000000:ℚ) (1755293254909,1759823043270), powerIntervalFromScaled (334195276376300251/1000000000000000000:ℚ) (2002490867475,2007266798582)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8522302445105,8528642959752), powerIntervalFromScaled (15997712629/17131648000:ℚ) (8630904470460,8636817090211)⟩,⟨powerIntervalFromScaled (42607841183650363/250000000000000000:ℚ) (745522084552,748394684925), powerIntervalFromScaled (3852460202448861/20000000000000000:ℚ) (892194711071,895394224385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5947528206585,5961919503832)⟩,⟨powerIntervalFromScaled (109480280843125363/250000000000000000:ℚ) (2977308806773,2982656818565), powerIntervalFromScaled (9237595503466861/20000000000000000:ℚ) (3219339445272,3224748855206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7172106943258,7183203449966), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7336198438895,7346775789061)⟩,⟨powerIntervalFromScaled (74858873712400363/250000000000000000:ℚ) (1704453613771,1708926601763), powerIntervalFromScaled (6552851206142861/20000000000000000:ℚ) (1945144449204,1949867527833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (15997712629/17131648000:ℚ) (8630904470460,8636817090211), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8740242390616,8745717820815)⟩,⟨powerIntervalFromScaled (42317333271640583/250000000000000000:ℚ) (738075595003,740930520316), powerIntervalFromScaled (95426759316962091/500000000000000000:ℚ) (880194713407,883368911898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5947528206585,5961919503832), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6066582865276,6080701664711)⟩,⟨powerIntervalFromScaled (108942737174240583/250000000000000000:ℚ) (2955883913528,2961225119094), powerIntervalFromScaled (229595572510712091/500000000000000000:ℚ) (3191879916325,3197283755510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7336198438895,7346775789061), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7502276945680,7512311526282)⟩,⟨powerIntervalFromScaled (73152490634965583/250000000000000000:ℚ) (1647750665450,1652157646069), powerIntervalFromScaled (160162060895212091/500000000000000000:ℚ) (1881727654869,1886389364071)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8740242390616,8745717820815), powerIntervalFromScaled (952094167/1007744000:ℚ) (8850316852180,8855345747425)⟩,⟨powerIntervalFromScaled (167467955657011359/1000000000000000000:ℚ) (726579247146,729406665162), powerIntervalFromScaled (37689537479239383/200000000000000000:ℚ) (863962574783,867102143396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6066582865276,6080701664711), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6186900515920,6200732912024)⟩,⟨powerIntervalFromScaled (432929239197111359/1000000000000000000:ℚ) (2927644109492,2932975992076), powerIntervalFromScaled (91162727986039383/200000000000000000:ℚ) (3157491121623,3162887490327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7502276945680,7512311526282), powerIntervalFromScaled (267237269/302323200:ℚ) (7670345569397,7679813525765)⟩,⟨powerIntervalFromScaled (285021177823011359/1000000000000000000:ℚ) (1585429071857,1589760161837), powerIntervalFromScaled (62448846377959383/200000000000000000:ℚ) (1812495202294,1817086291492)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (952094167/1007744000:ℚ) (8850316852180,8855345747425), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8961128498556,8965701462913)⟩,⟨powerIntervalFromScaled (82515723890062113/500000000000000000:ℚ) (711121283039,713911288263), powerIntervalFromScaled (185410258229250551/1000000000000000000:ℚ) (843607025970,846702526876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6186900515920,6200732912024), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144)⟩,⟨powerIntervalFromScaled (214700054828512113/500000000000000000:ℚ) (2892693425219,2898013209973), powerIntervalFromScaled (451751891855250551/1000000000000000000:ℚ) (3116293030459,3121679718310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7670345569397,7679813525765), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7840407388604,7849284626244)⟩,⟨powerIntervalFromScaled (138336565723512113/500000000000000000:ℚ) (1517762766892,1522007337973), powerIntervalFromScaled (303407386507550551/1000000000000000000:ℚ) (1737729981636,1742240397639)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8961128498556,8965701462913), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9072677969982,9076785557203)⟩,⟨powerIntervalFromScaled (80982117319048207/500000000000000000:ℚ) (691813140363,694555712070), powerIntervalFromScaled (90873110093143633/500000000000000000:ℚ) (819258915170,822300745575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144), powerIntervalFromScaled (3348482369/4111595520:ℚ) (6431331706482,6444549046998)⟩,⟨powerIntervalFromScaled (212593942829298207/500000000000000000:ℚ) (2851153154611,2856457746145), powerIntervalFromScaled (223505390510793633/500000000000000000:ℚ) (3068422740643,3073797165446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7840407388604,7849284626244), powerIntervalFromScaled (7726969997/8565824000:ℚ) (8012465455148,8020727641533)⟩,⟨powerIntervalFromScaled (133785013102548207/500000000000000000:ℚ) (1445056650123,1449203264246), powerIntervalFromScaled (146909165590743633/500000000000000000:ℚ) (1657744593888,1662163415625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9072677969982,9076785557203), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9184965903563,9188598617297)⟩,⟨powerIntervalFromScaled (158270974842939083/1000000000000000000:ℚ) (668789929062,671474892591), powerIntervalFromScaled (7098433558564969/40000000000000000:ℚ) (791071725632,794050079045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3348482369/4111595520:ℚ) (6431331706482,6444549046998), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265)⟩,⟨powerIntervalFromScaled (420297127146139083/1000000000000000000:ℚ) (2803162064846,2808447986346), powerIntervalFromScaled (17663818612564969/40000000000000000:ℚ) (3014034729742,3019393878041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (8012465455148,8020727641533), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8186522794663,8194145360997)⟩,⟨powerIntervalFromScaled (257716300472939083/1000000000000000000:ℚ) (1367648667053,1371685016381), powerIntervalFromScaled (11339283617900969/40000000000000000:ℚ) (1572883223537,1577198601292)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9184965903563,9188598617297), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9411759690149,9414413968486)⟩,⟨powerIntervalFromScaled (71314657123566341/500000000000000000:ℚ) (574089043868,576524191763), powerIntervalFromScaled (178351414517597189/1000000000000000000:ℚ) (796903603889,799895211191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765)⟩,⟨powerIntervalFromScaled (201051307709616341/500000000000000000:ℚ) (2626924541739,2632131290847), powerIntervalFromScaled (441303137873697189/1000000000000000000:ℚ) (3011107600346,3016465885468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8186522794663,8194145360997), powerIntervalFromScaled (397992053/428291200:ℚ) (8540647266980,8546915950365)⟩,⟨powerIntervalFromScaled (114689558029616341/500000000000000000:ℚ) (1152782232591,1156477192874), powerIntervalFromScaled (278195725407597189/1000000000000000000:ℚ) (1530034175008,1534294762888)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9411759690149,9414413968486), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874236501741,9874817771592)⟩,⟨powerIntervalFromScaled (54422797251638609/500000000000000000:ℚ) (386120153906,387985866072), powerIntervalFromScaled (86807660811160807/500000000000000000:ℚ) (766046904355,768967654242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147)⟩,⟨powerIntervalFromScaled (181289548623888609/500000000000000000:ℚ) (2256920202746,2261902163739), powerIntervalFromScaled (217020955545010807/500000000000000000:ℚ) (2938691124619,2944026702072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8540647266980,8546915950365), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9273017816366,9276273700998)⟩,⟨powerIntervalFromScaled (84350000781338609/500000000000000000:ℚ) (734435924770,737282170411), powerIntervalFromScaled (130363281969610807/500000000000000000:ℚ) (1391152257836,1395222757830)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874236501741,9874817771592), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (31031751568971281/1000000000000000000:ℚ) (61241084625,61705069125), powerIntervalFromScaled (70133174913062769/500000000000000000:ℚ) (560187783387,562584392189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (197501228096662769/500000000000000000:ℚ) (2559145792479,2564317489259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9273017816366,9276273700998), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (31031751568971281/1000000000000000000:ℚ) (61241084625,61705069125), powerIntervalFromScaled (100194109181812769/500000000000000000:ℚ) (945462335786,948771372008)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (811564613681/5000000000000:ℚ) (693999597647,696747580499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (400278851477/10000000000000:ℚ) (88973582405,89598091490), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3075058422747/10000000000000:ℚ) (1772280735535,1776829013199)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13427989960442,13446497955110)⟩,⟨powerIntervalFromScaled (16802257641975363/250000000000000000:ℚ) (190325341460,191445487406), powerIntervalFromScaled (159711738958250551/1000000000000000000:ℚ) (677741895433,680449396036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11533685094210,11541377867013)⟩,⟨powerIntervalFromScaled (30800269851449449/1000000000000000000:ℚ) (60571954526,61031862655), powerIntervalFromScaled (33507457476874637/250000000000000000:ℚ) (524024611181,526318529668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15283795990229,15314122813595)⟩,⟨powerIntervalFromScaled (52879784012950363/250000000000000000:ℚ) (1023510959998,1026972489655), powerIntervalFromScaled (346474224806750551/1000000000000000000:ℚ) (2111367783398,2116237414822)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13427989960442,13446497955110), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13704090444136,13724284213987)⟩,⟨powerIntervalFromScaled (100359939922211193/1000000000000000000:ℚ) (342767651179,344484652233), powerIntervalFromScaled (152243630298000251/1000000000000000000:ℚ) (631754102959,634343908488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11533685094210,11541377867013), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11872152206718,11881676515512)⟩,⟨powerIntervalFromScaled (32017139549499749/1000000000000000000:ℚ) (64115517194,64596890392), powerIntervalFromScaled (89070546700988807/1000000000000000000:ℚ) (287710471271,289226684311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15283795990229,15314122813595), powerIntervalFromScaled (15898569661/12848736000:ℚ) (15774113713200,15807745807907)⟩,⟨powerIntervalFromScaled (285940542900911193/1000000000000000000:ℚ) (1592938390940,1597278814958), powerIntervalFromScaled (360589789690000251/1000000000000000000:ℚ) (2238774507067,2243743242407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13704090444136,13724284213987), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13983186445081,14005110860548)⟩,⟨powerIntervalFromScaled (6530280122768091/62500000000000000:ℚ) (363634249796,365423787147), powerIntervalFromScaled (1991135598483367/12500000000000000:ℚ) (675122835266,677823760514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11872152206718,11881676515512), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176)⟩,⟨powerIntervalFromScaled (231165856981633/12500000000000000:ℚ) (28655433528,28905036764), powerIntervalFromScaled (4919333861094409/62500000000000000:ℚ) (239966551654,241296005195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/12848736000:ℚ) (15774113713200,15807745807907), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16272687586654,16309754132959)⟩,⟨powerIntervalFromScaled (19467925554418091/62500000000000000:ℚ) (1806047714948,1810632030107), powerIntervalFromScaled (4871939688997117/12500000000000000:ℚ) (2509418801732,2514563093658)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13983186445081,14005110860548), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14123859001280,14146665674203)⟩,⟨powerIntervalFromScaled (5988743111313109/50000000000000000:ℚ) (444319564742,446373654776), powerIntervalFromScaled (37522805605336227/250000000000000000:ℚ) (618692129545,621247614551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12389643229639,12402055053749)⟩,⟨powerIntervalFromScaled (6092459906013773/250000000000000000:ℚ) (42958143865,43306350642), powerIntervalFromScaled (2847993047396891/50000000000000000:ℚ) (149299746437,150232455993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16272687586654,16309754132959), powerIntervalFromScaled (32495752511/25697472000:ℚ) (16525075845823,16563908525259)⟩,⟨powerIntervalFromScaled (17436248819178109/50000000000000000:ℚ) (2131523317411,2136409368643), powerIntervalFromScaled (97953876881736227/250000000000000000:ℚ) (2528906923709,2534062128100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14123859001280,14146665674203), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14265281916909,14288982194481)⟩,⟨powerIntervalFromScaled (15079258856199689/125000000000000000:ℚ) (449004144412,451072883529), powerIntervalFromScaled (151765829681060039/1000000000000000000:ℚ) (628847051155,631429253358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12389643229639,12402055053749), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12564755868787,12578168010630)⟩,⟨powerIntervalFromScaled (19315588704039961/1000000000000000000:ℚ) (30544312569,30807455693), powerIntervalFromScaled (6598438289312811/125000000000000000:ℚ) (133531302098,134387720228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/25697472000:ℚ) (16525075845823,16563908525259), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16779534435667,16820166099002)⟩,⟨powerIntervalFromScaled (45094469412987189/125000000000000000:ℚ) (2240286596979,2245256442721), powerIntervalFromScaled (404884220133160039/1000000000000000000:ℚ) (2653631381557,2658851226746)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14265281916909,14288982194481), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14407455681215,14432060953515)⟩,⟨powerIntervalFromScaled (60488122725259127/500000000000000000:ℚ) (450874101277,452948667586), powerIntervalFromScaled (152925476775614249/1000000000000000000:ℚ) (635910004690,638510645403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12564755868787,12578168010630), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12741178332877,12755609873497)⟩,⟨powerIntervalFromScaled (14719631226185751/1000000000000000000:ℚ) (20500950621,20689784480), powerIntervalFromScaled (24538179680840873/500000000000000000:ℚ) (119985962522,120774639800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16779534435667,16820166099002), powerIntervalFromScaled (10987164879/8565824000:ℚ) (17036065426923,17078529108120)⟩,⟨powerIntervalFromScaled (186200748663159127/500000000000000000:ℚ) (2347196584386,2352241163377), powerIntervalFromScaled (417572292236114249/1000000000000000000:ℚ) (2776537117965,2781812157737)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14407455681215,14432060953515), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14550380781494,14575902481338)⟩,⟨powerIntervalFromScaled (60399148872025717/500000000000000000:ℚ) (449901322389,451972858749), powerIntervalFromScaled (153566727695327877/1000000000000000000:ℚ) (639826383169,642437197665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12741178332877,12755609873497), powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786)⟩,⟨powerIntervalFromScaled (10585326259872123/1000000000000000000:ℚ) (12637723532,12763272402), powerIntervalFromScaled (22914718544874283/500000000000000000:ℚ) (108520334180,109249899284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/8565824000:ℚ) (17036065426923,17078529108120), powerIntervalFromScaled (331943657/256974720:ℚ) (17294670877700,17338999792958)⟩,⟨powerIntervalFromScaled (191829636157425717/500000000000000000:ℚ) (2452041413881,2457152268012), powerIntervalFromScaled (429876458857327877/1000000000000000000:ℚ) (2897403134511,2902724585797)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (57/128:ℚ) (1756424575202,1770691310741)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14550380781494,14575902481338), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14622125234374,14648109448613)⟩,⟨powerIntervalFromScaled (127668989728448171/1000000000000000000:ℚ) (487942142817,490129902438), powerIntervalFromScaled (146446472802536511/1000000000000000000:ℚ) (596773116370,599270084012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786), powerIntervalFromScaled (232463094817/205579776000:ℚ) (13008270563794,13024267207079)⟩,⟨powerIntervalFromScaled (15937751350863489/1000000000000000000:ℚ) (23037730089,23245912769), powerIntervalFromScaled (35477906694551829/1000000000000000000:ℚ) (74536373992,75079235499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17294670877700,17338999792958), powerIntervalFromScaled (22207200821/17131648000:ℚ) (17424752165154,17470026210206)⟩,⟨powerIntervalFromScaled (402097999349048171/1000000000000000000:ℚ) (2626880293315,2632087020392), powerIntervalFromScaled (428638148961836511/1000000000000000000:ℚ) (2885164923567,2890482020753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1756424575202,1770691310741), powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883)⟩ ![
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14622125234374,14648109448613), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14694057703108,14720507305908)⟩,⟨powerIntervalFromScaled (127271682962568973/1000000000000000000:ℚ) (485715714711,487896796969), powerIntervalFromScaled (73145243834922831/500000000000000000:ℚ) (595840675497,598335127585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232463094817/205579776000:ℚ) (13008270563794,13024267207079), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13097957510644,13114485507780)⟩,⟨powerIntervalFromScaled (7155846071477169/500000000000000000:ℚ) (19672716947,19855134777), powerIntervalFromScaled (34113784095431027/1000000000000000000:ℚ) (70369281894,70887834373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22207200821/17131648000:ℚ) (17424752165154,17470026210206), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17555352833637,17601580380445)⟩,⟨powerIntervalFromScaled (407534376040568973/1000000000000000000:ℚ) (2679156039974,2684388029207), powerIntervalFromScaled (217198897561772831/500000000000000000:ℚ) (2942227267721,2947564014888)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883), powerIntervalFromScaled (59/128:ℚ) (1891604725555,1906311948015)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14694057703108,14720507305908), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14766178248067,14793096118895)⟩,⟨powerIntervalFromScaled (25348575649019293/200000000000000000:ℚ) (482757433581,484929620080), powerIntervalFromScaled (146002866473737431/1000000000000000000:ℚ) (594122564547,596612375808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13097957510644,13114485507780), powerIntervalFromScaled (77986081233/68526592000:ℚ) (13187972805374,13205037004320)⟩,⟨powerIntervalFromScaled (12803044983762569/1000000000000000000:ℚ) (16706297873,16865291921), powerIntervalFromScaled (6573428200260707/200000000000000000:ℚ) (66628498307,67124915951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17555352833637,17601580380445), powerIntervalFromScaled (67087344589/51394944000:ℚ) (17686473136934,17733662579971)⟩,⟨powerIntervalFromScaled (82574478259599293/200000000000000000:ℚ) (2730804032437,2736059495772), powerIntervalFromScaled (440059512581337431/1000000000000000000:ℚ) (2998665076240,3004019645104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1891604725555,1906311948015), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14766178248067,14793096118895), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14838486929502,14865875953119)⟩,⟨powerIntervalFromScaled (126082221467286107/1000000000000000000:ℚ) (479069632927,481230692216), powerIntervalFromScaled (29116644403157641/200000000000000000:ℚ) (591618646357,594101681011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77986081233/68526592000:ℚ) (13187972805374,13205037004320), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13278316595137,13295921856694)⟩,⟨powerIntervalFromScaled (2282437525342359/200000000000000000:ℚ) (14112285784,14250153941), powerIntervalFromScaled (31738322802013893/1000000000000000000:ℚ) (63297938744,63774385981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67087344589/51394944000:ℚ) (17686473136934,17733662579971), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17818113328069,17866273084269)⟩,⟨powerIntervalFromScaled (418111710353986107/1000000000000000000:ℚ) (2781801461760,2787078682985), powerIntervalFromScaled (89124587026157641/200000000000000000:ℚ) (3054454587536,3059825226300)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (61/128:ℚ) (2032159119597,2047276549667)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14838486929502,14865875953119), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14910983807548,14938846873998)⟩,⟨powerIntervalFromScaled (125289363720802077/1000000000000000000:ℚ) (474655792129,476803478046), powerIntervalFromScaled (72515586406938939/500000000000000000:ℚ) (588329834858,590803944743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13278316595137,13295921856694), powerIntervalFromScaled (235453392581/205579776000:ℚ) (13368989026684,13387140224463)⟩,⟨powerIntervalFromScaled (5069746069811061/500000000000000000:ℚ) (11864462646,11983450291), powerIntervalFromScaled (30727669715697923/1000000000000000000:ℚ) (60362576535,60821206866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17818113328069,17866273084269), powerIntervalFromScaled (13510617343/10278988800:ℚ) (17950273659311,17999412168007)⟩,⟨powerIntervalFromScaled (423252003577502077/1000000000000000000:ℚ) (2832126088709,2837423422464), powerIntervalFromScaled (225543851107388939/500000000000000000:ℚ) (3109572600976,3114957633367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2032159119597,2047276549667), powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265)⟩ ![
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14910983807548,14938846873998), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14983668942221,15012008946823)⟩,⟨powerIntervalFromScaled (24872792227506843/200000000000000000:ℚ) (469520560310,471652610346), powerIntervalFromScaled (144346342924465907/1000000000000000000:ℚ) (584258111267,586721133965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235453392581/205579776000:ℚ) (13368989026684,13387140224463), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13459990246362,13478692266757)⟩,⟨powerIntervalFromScaled (8985325082134093/1000000000000000000:ℚ) (9936677037,10038967479), powerIntervalFromScaled (5967103389773157/200000000000000000:ℚ) (57808572245,58251527651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13510617343/10278988800:ℚ) (17950273659311,17999412168007), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18082954382183,18133080105049)⟩,⟨powerIntervalFromScaled (85658589262766843/200000000000000000:ℚ) (2881756229086,2887072099847), powerIntervalFromScaled (456453458747065907/1000000000000000000:ℚ) (3163996462798,3169394287069)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265), powerIntervalFromScaled (63/128:ℚ) (2178114702593,2193610118790)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14983668942221,15012008946823), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15056542393418,15085362236758)⟩,⟨powerIntervalFromScaled (12330567473627049/100000000000000000:ℚ) (463669783739,465783917430), powerIntervalFromScaled (28705672354394363/200000000000000000:ℚ) (579406542833,581856299796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13459990246362,13478692266757), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13551320400121,13570578142277)⟩,⟨powerIntervalFromScaled (1590009535225637/200000000000000000:ℚ) (8302981959,8390686908), powerIntervalFromScaled (2906219484962951/100000000000000000:ℚ) (55623405392,56052816324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18082954382183,18133080105049), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18216155747460,18267277168459)⟩,⟨powerIntervalFromScaled (43323421873247049/100000000000000000:ℚ) (2930670739988,2936003641015), powerIntervalFromScaled (92343970988414363/200000000000000000:ℚ) (3217704052882,3223113140789)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2178114702593,2193610118790), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15056542393418,15085362236758), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (61057085138386957/500000000000000000:ℚ) (457110537059,459204454423), powerIntervalFromScaled (142576863987589983/1000000000000000000:ℚ) (573779304318,576213599000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13551320400121,13570578142277), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (7034015967010017/1000000000000000000:ℚ) (6937829244,7012979710), powerIntervalFromScaled (14204014526463043/500000000000000000:ℚ) (53796005620,54213991598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18216155747460,18267277168459), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (219037752840486957/500000000000000000:ℚ) (2978849006924,2984197499182), powerIntervalFromScaled (466886546153589983/1000000000000000000:ℚ) (3270673772337,3276092668082)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (65/128:ℚ) (2329497678811,2345336962918)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (41671668073/34263296000:ℚ) (15202854484399,15232642727992)⟩,⟨powerIntervalFromScaled (60394559060450029/500000000000000000:ℚ) (449851158700,451922538728), powerIntervalFromScaled (70745744626959753/500000000000000000:ℚ) (567381702368,569798318377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13734968091697,13755352025668)⟩,⟨powerIntervalFromScaled (3118790489240247/500000000000000000:ℚ) (5816341980,5880880235), powerIntervalFromScaled (13936670309999971/500000000000000000:ℚ) (52316879976,52725550800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18484121404642,18537259762655)⟩,⟨powerIntervalFromScaled (221408248273350029/500000000000000000:ℚ) (3026270931735,3031633642790), powerIntervalFromScaled (235976596360109753/500000000000000000:ℚ) (3322884531842,3328311850989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2329497678811,2345336962918), powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072)⟩ ![
    ⟨⟨powerIntervalFromScaled (41671668073/34263296000:ℚ) (15202854484399,15232642727992), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15276293243397,15306570058995)⟩,⟨powerIntervalFromScaled (1864534267175463/15625000000000000:ℚ) (441901290873,443947790084), powerIntervalFromScaled (140271882157662341/1000000000000000000:ℚ) (560220203029,562616902300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13734968091697,13755352025668), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13827285919439,13848240348819)⟩,⟨powerIntervalFromScaled (5561088859937659/1000000000000000000:ℚ) (4914690866,4970464396), powerIntervalFromScaled (107259555355353/3906250000000000:ℚ) (51178232569,51579690107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18484121404642,18537259762655), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18618886194418,18673045835605)⟩,⟨powerIntervalFromScaled (13983027660110301/31250000000000000:ℚ) (3072916921253,3078292544140), powerIntervalFromScaled (476919459818662341/1000000000000000000:ℚ) (3374315740691,3379750169065)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072), powerIntervalFromScaled (67/128:ℚ) (2486333554497,2502480734568)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15276293243397,15306570058995), powerIntervalFromScaled (41859556283/34263296000:ℚ) (15349920557352,15380688866518)⟩,⟨powerIntervalFromScaled (14717134297900151/125000000000000000:ℚ) (433271924641,435291175723), powerIntervalFromScaled (111134153638659/800000000000000:ℚ) (552302462657,554676983661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13827285919439,13848240348819), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13919933261115,13941463135760)⟩,⟨powerIntervalFromScaled (4003904821981/800000000000000:ℚ) (4210601224,4259359956), powerIntervalFromScaled (3395457251574849/125000000000000000:ℚ) (50374072679,50770413192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18618886194418,18673045835605), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18754172622354,18809362119260)⟩,⟨powerIntervalFromScaled (56499546185662651/125000000000000000:ℚ) (3118767876659,3124155168734), powerIntervalFromScaled (385428013858019/800000000000000:ℚ) (3424947296493,3430387589042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2486333554497,2502480734568), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (41859556283/34263296000:ℚ) (15349920557352,15380688866518), powerIntervalFromScaled (616963241/503872000:ℚ) (15423736485583,15454999215101)⟩,⟨powerIntervalFromScaled (116009445364259007/1000000000000000000:ℚ) (423975450660,425965061214), powerIntervalFromScaled (137428572903027807/1000000000000000000:ℚ) (543637362529,545987418522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13919933261115,13941463135760), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084)⟩,⟨powerIntervalFromScaled (4569294298672193/1000000000000000000:ℚ) (3684009041,3727407429), powerIntervalFromScaled (26989284259440993/1000000000000000000:ℚ) (49900307446,50293624359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18754172622354,18809362119260), powerIntervalFromScaled (1017399767/755808000:ℚ) (18889980935573,18946208882752)⟩,⟨powerIntervalFromScaled (456434651864459007/1000000000000000000:ℚ) (3163805183489,3169202965245), powerIntervalFromScaled (486549539668127807/1000000000000000000:ℚ) (3474759575484,3480204555130)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (69/128:ℚ) (2648647177124,2665064468268)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15423736485583,15454999215101), powerIntervalFromScaled (42047444493/34263296000:ℚ) (15497741087295,15529501169165)⟩,⟨powerIntervalFromScaled (28536748384046477/250000000000000000:ℚ) (414025716251,415983267656), powerIntervalFromScaled (67902091598879293/500000000000000000:ℚ) (534235047533,536558324861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14106217061840,14128912726971)⟩,⟨powerIntervalFromScaled (2127330510820707/500000000000000000:ℚ) (3317859097,3357464736), powerIntervalFromScaled (6733907237678523/250000000000000000:ℚ) (49754815624,50147202656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18889980935573,18946208882752), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19026311380483,19083586394441)⟩,⟨powerIntervalFromScaled (115192859633796477/250000000000000000:ℚ) (3208010702228,3213417856105), powerIntervalFromScaled (245606352862679293/500000000000000000:ℚ) (3523733423406,3529181979865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2648647177124,2665064468268), powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595)⟩ ![
    ⟨⟨powerIntervalFromScaled (42047444493/34263296000:ℚ) (15497741087295,15529501169165), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15571934421579,15604194793007)⟩,⟨powerIntervalFromScaled (22429882076820089/200000000000000000:ℚ) (403438089658,405361136081), powerIntervalFromScaled (33511046445900911/250000000000000000:ℚ) (524106969346,526401125818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14106217061840,14128912726971), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14199853807712,14223139843189)⟩,⟨powerIntervalFromScaled (1015327299549089/250000000000000000:ℚ) (3098990791,3136300796), powerIntervalFromScaled (5400598432279911/200000000000000000:ℚ) (49937499507,50331054024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19026311380483,19083586394441), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19163164202777,19221494921920)⟩,⟨powerIntervalFromScaled (93001287940580089/200000000000000000:ℚ) (3251366759498,3256782228664), powerIntervalFromScaled (123943549668725911/250000000000000000:ℚ) (3571850146935,3577301235524)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595), powerIntervalFromScaled (71/128:ℚ) (2816462771334,2833110614453)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15571934421579,15604194793007), powerIntervalFromScaled (42235332703/34263296000:ℚ) (15646316547413,15679080150800)⟩,⟨powerIntervalFromScaled (110016391276649643/1000000000000000000:ℚ) (392229532441,394115600027), powerIntervalFromScaled (33037061941889297/250000000000000000:ℚ) (513265934606,515528597948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14199853807712,14223139843189), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14293820641171,14317702047096)⟩,⟨powerIntervalFromScaled (997390650710703/250000000000000000:ℚ) (3018994576,3055459837), powerIntervalFromScaled (27191670110050357/1000000000000000000:ℚ) (50450313036,50847139497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19163164202777,19221494921920), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19300539647444,19359934732019)⟩,⟨powerIntervalFromScaled (469139369396449643/1000000000000000000:ℚ) (3293856139748,3299278926861), powerIntervalFromScaled (125058426472364297/250000000000000000:ℚ) (3619091505597,3624544146017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2816462771334,2833110614453), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (42235332703/34263296000:ℚ) (15646316547413,15679080150800), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15720887523661,15754157306597)⟩,⟨powerIntervalFromScaled (107747635363376459/1000000000000000000:ℚ) (380418681210,382265267472), powerIntervalFromScaled (65058020199568077/500000000000000000:ℚ) (501726158670,503954925079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14293820641171,14317702047096), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643)⟩,⟨powerIntervalFromScaled (2019870448131923/500000000000000000:ℚ) (3074872511,3111928161), powerIntervalFromScaled (27501955260823541/1000000000000000000:ℚ) (51297265166,51699478524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19300539647444,19359934732019), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19438437958766,19498906090814)⟩,⟨powerIntervalFromScaled (473169945366476459/1000000000000000000:ℚ) (3335462077462,3340891243420), powerIntervalFromScaled (252295459410418077/500000000000000000:ℚ) (3665439704171,3670892979271)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (73/128:ℚ) (2989803971958,3006641070594)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15720887523661,15754157306597), powerIntervalFromScaled (42423220913/34263296000:ℚ) (15795647409077,15829426324332)⟩,⟨powerIntervalFromScaled (52671422738142607/500000000000000000:ℚ) (368025940093,369830513560), powerIntervalFromScaled (127947238961996429/1000000000000000000:ℚ) (489503325654,491695758469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14482745140314,14507832337376)⟩,⟨powerIntervalFromScaled (4212159733603571/1000000000000000000:ℚ) (3269342055,3308440731), powerIntervalFromScaled (13967068211057393/500000000000000000:ℚ) (52484398740,52894127652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19438437958766,19498906090814), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19576859380329,19638409263626)⟩,⟨powerIntervalFromScaled (238548944493392607/500000000000000000:ℚ) (3376168249828,3381602912495), powerIntervalFromScaled (508845532891396429/1000000000000000000:ℚ) (3710877385530,3716330440056)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2989803971958,3006641070594), powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750)⟩ ![
    ⟨⟨powerIntervalFromScaled (42423220913/34263296000:ℚ) (15795647409077,15829426324332), powerIntervalFromScaled (21258582509/17131648000:ℚ) (15870596262300,15904887267815)⟩,⟨powerIntervalFromScaled (82241382427781/800000000000000:ℚ) (355073585683,356833585837), powerIntervalFromScaled (62820761333884149/500000000000000000:ℚ) (476614655552,478768284067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14482745140314,14507832337376), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14577703089793,14603400732439)⟩,⟨powerIntervalFromScaled (2253565434915851/500000000000000000:ℚ) (3610703574,3653347174), powerIntervalFromScaled (22790799073259/800000000000000:ℚ) (54019746248,54439135967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19576859380329,19638409263626), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19715804155022,19778444515027)⟩,⟨powerIntervalFromScaled (384738340127941/800000000000000:ℚ) (3415958769851,3421398102769), powerIntervalFromScaled (256498623694484149/500000000000000000:ℚ) (3755387623898,3760839663223)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750), powerIntervalFromScaled (75/128:ℚ) (3168693854405,3185677209834)⟩ ![
    ⟨⟨powerIntervalFromScaled (21258582509/17131648000:ℚ) (15870596262300,15904887267815), powerIntervalFromScaled (42611109123/34263296000:ℚ) (15945734141858,15980540200738)⟩,⟨powerIntervalFromScaled (50061996477114827/500000000000000000:ℚ) (341585886548,343298724115), powerIntervalFromScaled (30799643639129393/250000000000000000:ℚ) (463078979438,465191297884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14577703089793,14603400732439), powerIntervalFromScaled (49183886951/41115955200:ℚ) (14672991694451,14699304832575)⟩,⟨powerIntervalFromScaled (1231240564945607/250000000000000000:ℚ) (4112316270,4160082405), powerIntervalFromScaled (14582662148235173/500000000000000000:ℚ) (55913264818,56344479659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19715804155022,19778444515027), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19855272525044,19919012108848)⟩,⟨powerIntervalFromScaled (242322391113214827/500000000000000000:ℚ) (3454818179876,3460261410964), powerIntervalFromScaled (129261441341879393/250000000000000000:ℚ) (3798953918518,3804404207355)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3168693854405,3185677209834), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (42611109123/34263296000:ℚ) (15945734141858,15980540200738), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16021061106171,16056385186673)⟩,⟨powerIntervalFromScaled (3040917298724093/31250000000000000:ℚ) (327589239908,329252297575), powerIntervalFromScaled (24123616279980511/200000000000000000:ℚ) (448916823893,450985290618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49183886951/41115955200:ℚ) (14672991694451,14699304832575), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131)⟩,⟨powerIntervalFromScaled (1093191630859489/200000000000000000:ℚ) (4791825819,4846386780), powerIntervalFromScaled (468201424711391/15625000000000000:ℚ) (58176753589,58621978872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19855272525044,19919012108848), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19995264731908,20060112308179)⟩,⟨powerIntervalFromScaled (15258224746180343/31250000000000000:ℚ) (3492731445518,3498177855752), powerIntervalFromScaled (104198158710100511/200000000000000000:ℚ) (3841560187683,3847008048783)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16021061106171,16056385186673), powerIntervalFromScaled (21446470719/17131648000:ℚ) (16172282522173,16208651571274)⟩,⟨powerIntervalFromScaled (16743324185168569/200000000000000000:ℚ) (262695520570,264115489636), powerIntervalFromScaled (25104532365532601/200000000000000000:ℚ) (475953211903,478104835139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14960842847335,14989032894907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8305676033151431/200000000000000000:ℚ) (93909993409,94561587625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19995264731908,20060112308179), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20276821618809,20343911572073)⟩,⟨powerIntervalFromScaled (96227396699908569/200000000000000000:ℚ) (3418189927850,3423629502236), powerIntervalFromScaled (107809732381512601/200000000000000000:ℚ) (4038503678033,4043931340897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (21446470719/17131648000:ℚ) (16172282522173,16208651571274), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16324260975444,16361686927823)⟩,⟨powerIntervalFromScaled (77086677191488077/1000000000000000000:ℚ) (232742774470,234042803345), powerIntervalFromScaled (59854818273417309/500000000000000000:ℚ) (443964580580,446017557566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14960842847335,14989032894907), powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (44057290292311923/1000000000000000000:ℚ) (102419165414,103116551199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20276821618809,20343911572073), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20560476734261,20629844396827)⟩,⟨powerIntervalFromScaled (487540586855088077/1000000000000000000:ℚ) (3485149549534,3490595372984), powerIntervalFromScaled (273262691723617309/500000000000000000:ℚ) (4120959495001,4126374435610)⟩⟩])

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16324260975444,16361686927823), powerIntervalFromScaled (21634358929/17131648000:ℚ) (16476996929368,16515491760644)⟩,⟨powerIntervalFromScaled (13980711117792449/200000000000000000:ℚ) (201625590583,202794916690), powerIntervalFromScaled (113341589941156177/1000000000000000000:ℚ) (409746395643,411690049816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15349282067223,15380046107043)⟩,⟨powerIntervalFromScaled (202975418943823/1000000000000000000:ℚ) (38190005,38902302), powerIntervalFromScaled (9416519062107551/200000000000000000:ℚ) (112902016806,113654375242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20560476734261,20629844396827), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20846231986086,20917912861026)⟩,⟨powerIntervalFromScaled (98705026294132449/200000000000000000:ℚ) (3548099979190,3553549938747), powerIntervalFromScaled (553583699979356177/1000000000000000000:ℚ) (4199286323404,4204686914950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (21634358929/17131648000:ℚ) (16476996929368,16515491760644), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16630490845599,16670066572195)⟩,⟨powerIntervalFromScaled (31082562240935397/500000000000000000:ℚ) (169739779483,170767723123), powerIntervalFromScaled (106416167464381591/1000000000000000000:ℚ) (373540997892,375364343403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15349282067223,15380046107043), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15545491758556,15577573634575)⟩,⟨powerIntervalFromScaled (2833126297618409/1000000000000000000:ℚ) (1826989276,1850432926), powerIntervalFromScaled (25303180866314603/500000000000000000:ℚ) (125514380594,126330966976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20846231986086,20917912861026), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21134089271518,21208119031848)⟩,⟨powerIntervalFromScaled (249544315076835397/500000000000000000:ℚ) (3606942401082,3612394730148), powerIntervalFromScaled (560221413429681591/1000000000000000000:ℚ) (4273372805599,4278757832966)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16630490845599,16670066572195), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16939754402996,16981528132075)⟩,⟨powerIntervalFromScaled (3698599578608827/125000000000000000:ℚ) (57108507312,57547137086), powerIntervalFromScaled (28635672965963739/250000000000000000:ℚ) (416133346029,418097717829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15545491758556,15577573634575), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9863889009428673/125000000000000000:ℚ) (240869696614,242202805993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21134089271518,21208119031848), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21716117479955,21794952705894)⟩,⟨powerIntervalFromScaled (59993579902596327/125000000000000000:ℚ) (3405809524276,3411247731521), powerIntervalFromScaled (148971287311438739/250000000000000000:ℚ) (4678410639800,4683677778812)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16939754402996,16981528132075), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17252055306683,17296075590367)⟩,⟨powerIntervalFromScaled (10040152713314197/1000000000000000000:ℚ) (11694296808,11811830631), powerIntervalFromScaled (19607762657752027/200000000000000000:ℚ) (331198774581,332874753347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16343623410578,16381184494523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (89745605561385803/1000000000000000000:ℚ) (290915606778,292443911535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21716117479955,21794952705894), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22306576330436,22390361733466)⟩,⟨powerIntervalFromScaled (487676460409214197/1000000000000000000:ℚ) (3486574795203,3492020730820), powerIntervalFromScaled (121493485519732027/200000000000000000:ℚ) (4812442101313,4817658562893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17252055306683,17296075590367), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (79269926482943001/1000000000000000000:ℚ) (242478453902,243818062904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16343623410578,16381184494523), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137)⟩,⟨powerIntervalFromScaled (2990668508856999/1000000000000000000:ℚ) (1977974751,2003120206), powerIntervalFromScaled (20522629031446453/200000000000000000:ℚ) (354118263545,355874948619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22306576330436,22390361733466), powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051)⟩,⟨powerIntervalFromScaled (98736429365713547/200000000000000000:ℚ) (3549756423595,3555206469517), powerIntervalFromScaled (617334861882543001/1000000000000000000:ℚ) (4927575959216,4932744469075)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18207218285287,18258272753664)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47036278562274693/500000000000000000:ℚ) (311725793285,313331354469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87872127957674693/500000000000000000:ℚ) (779869361351,782822076102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24128684041734,24228201495941)⟩,⟨powerIntervalFromScaled (219867893610125307/500000000000000000:ℚ) (2995428882713,3000782472487), powerIntervalFromScaled (13751898993124657/20000000000000000:ℚ) (5771914788760,5776615466395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18207218285287,18258272753664), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18859246227972,18915238760339)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19295656330514407/125000000000000000:ℚ) (644713977095,647337438437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338)⟩,⟨powerIntervalFromScaled (799617432663693/1000000000000000000:ℚ) (285516340,289976213), powerIntervalFromScaled (27125651897539407/125000000000000000:ℚ) (1062697119690,1066231836957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24128684041734,24228201495941), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25385843090116,25496596220365)⟩,⟨powerIntervalFromScaled (54722665625073093/125000000000000000:ℚ) (2975914322629,2981261898391), powerIntervalFromScaled (700347274770036307/1000000000000000000:ℚ) (5929662909342,5934255039042)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18859246227972,18915238760339), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (184727688601512769/500000000000000000:ℚ) (2320000915392,2325027181688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206071008776062769/500000000000000000:ℚ) (2723718766994,2728971096355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25385843090116,25496596220365), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (141602154505687231/500000000000000000:ℚ) (1570622275983,1574934806413), powerIntervalFromScaled (419898987517261971/500000000000000000:ℚ) (7740027388491,7742965050243)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T22Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T22Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T22Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T22Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T22Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T22Pack4Fast.wy smallRowParametersB4T22Pack4Fast.wz smallRowParametersB4T22Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8673786273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5324482273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-70623/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9266039273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5779407273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-246921/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9014732273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7481748273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-653593/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9072846273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2619646273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-24089/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB4T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB4T20Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB4T21Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB4T22Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
