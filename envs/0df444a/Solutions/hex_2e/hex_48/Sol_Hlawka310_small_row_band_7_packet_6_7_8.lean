-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_6_7_8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:30:29.801353+00:00
-- url     : https://prove2.me/submissions/c7b708b6-7fa9-4f9c-a974-3dbb0ba21d12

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

def smallRowParametersB7T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6305854273129/8000000000000:ℚ),(3479638273129/8000000000000:ℚ),(177213/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (12240313/401523000:ℚ) (4957913767,5134026998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (566198641870158421/1000000000000000000:ℚ) (4356418276374,4361659611455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (214851361148,218669822307), powerIntervalFromScaled (18788821/214145600:ℚ) (49676960340,50900624465)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (547242530713558421/1000000000000000000:ℚ) (4145008182480,4150293909047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4957913767,5134026998), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (28469241144178703/62500000000000000:ℚ) (3170448480308,3175722929577), powerIntervalFromScaled (35133614926069299/40000000000000000:ℚ) (8273723886954,8275992993760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246)⟩,⟨powerIntervalFromScaled (25250984685172453/62500000000000000:ℚ) (2660817142093,2665919695260), powerIntervalFromScaled (34679872506181299/40000000000000000:ℚ) (8118095149448,8120544710092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/214145600:ℚ) (49676960340,50900624465), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (26431839729703703/62500000000000000:ℚ) (2844534085502,2849713610726), powerIntervalFromScaled (34954738739777299/40000000000000000:ℚ) (8212260003258,8214600888363)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1045017580248,1055900582966)⟩,⟨powerIntervalFromScaled (385757595461020029/500000000000000000:ℚ) (6845883373068,6849638291477), powerIntervalFromScaled (6831187133287309/7812500000000000:ℚ) (8219447538159,8221780063805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624)⟩,⟨powerIntervalFromScaled (355536167278120029/500000000000000000:ℚ) (6076748819070,6081130511783), powerIntervalFromScaled (25725827041308611/31250000000000000:ℚ) (7526414572812,7529510097517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (882523/2141456:ℚ) (1447894079296,1460786085612)⟩,⟨powerIntervalFromScaled (365513320328720029/500000000000000000:ℚ) (6327462960765,6331654997258), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1045017580248,1055900582966), powerIntervalFromScaled (497627963/1284873600:ℚ) (1264552102476,1276604245171)⟩,⟨powerIntervalFromScaled (812481715180836277/1000000000000000000:ℚ) (7383342944417,7386584764433), powerIntervalFromScaled (864932569919825311/1000000000000000000:ℚ) (8089875051989,8092356874781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159)⟩,⟨powerIntervalFromScaled (747810106982036277/1000000000000000000:ℚ) (6540796740624,6544816061753), powerIntervalFromScaled (804769586433825311/1000000000000000000:ℚ) (7281187686647,7284531515689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/2141456:ℚ) (1447894079296,1460786085612), powerIntervalFromScaled (951986479/2141456000:ℚ) (1707926361529,1721828632952)⟩,⟨powerIntervalFromScaled (767959276402736277/1000000000000000000:ℚ) (6799839270330,6803635374281), powerIntervalFromScaled (824644920015025311/1000000000000000000:ℚ) (7545366620626,7548442469734)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1264552102476,1276604245171), powerIntervalFromScaled (674132563/1606092000:ℚ) (1506902845992,1520041706756)⟩,⟨powerIntervalFromScaled (203999542895781503/250000000000000000:ℚ) (7430070897491,7433265373659), powerIntervalFromScaled (434159298493364671/500000000000000000:ℚ) (8136181429645,8138610238868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189)⟩,⟨powerIntervalFromScaled (186818849084956503/250000000000000000:ℚ) (6533965711894,6537990721125), powerIntervalFromScaled (401948684968514671/500000000000000000:ℚ) (7269662552039,7273017760192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (951986479/2141456000:ℚ) (1707926361529,1721828632952), powerIntervalFromScaled (510724979/1070728000:ℚ) (1991348668231,2006144578911)⟩,⟨powerIntervalFromScaled (191846971091906503/250000000000000000:ℚ) (6792449691331,6796252363217), powerIntervalFromScaled (411990585540714671/500000000000000000:ℚ) (7536496364495,7539581431083)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1506902845992,1520041706756), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1772402832512,1786526229055)⟩,⟨powerIntervalFromScaled (25462846532241259/31250000000000000:ℚ) (7414286115624,7417496632272), powerIntervalFromScaled (216762201220142929/250000000000000000:ℚ) (8118806331155,8121255076920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577)⟩,⟨powerIntervalFromScaled (23194478546235009/31250000000000000:ℚ) (6469535689531,6473613839250), powerIntervalFromScaled (199635895833142929/250000000000000000:ℚ) (7199046003731,7202470355400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/1070728000:ℚ) (1991348668231,2006144578911), powerIntervalFromScaled (1090913437/2141456000:ℚ) (2298459605556,2314014437513)⟩,⟨powerIntervalFromScaled (23814445880810009/31250000000000000:ℚ) (6723697745398,6727560965931), powerIntervalFromScaled (204651055664167929/250000000000000000:ℚ) (7464760994087,7467920048023)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1772402832512,1786526229055), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2061364570642,2076351549354)⟩,⟨powerIntervalFromScaled (404461771457070643/500000000000000000:ℚ) (7336155425740,7339444621376), powerIntervalFromScaled (861126824588079289/1000000000000000000:ℚ) (8037928354970,8040469192552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572)⟩,⟨powerIntervalFromScaled (366332348596170643/500000000000000000:ℚ) (6348185783053,6352361492830), powerIntervalFromScaled (788720937122079289/1000000000000000000:ℚ) (7070052166948,7073600229306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/2141456000:ℚ) (2298459605556,2314014437513), powerIntervalFromScaled (290094229/535364000:ℚ) (2629541544539,2645703290369)⟩,⟨powerIntervalFromScaled (375994184406320643/500000000000000000:ℚ) (6594252277505,6598226731612), powerIntervalFromScaled (808521147283679289/1000000000000000000:ℚ) (7330824973612,7334119493419)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2061364570642,2076351549354), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2374082667768,2389794379646)⟩,⟨powerIntervalFromScaled (798342644099878597/1000000000000000000:ℚ) (7196399847935,7199826771159), powerIntervalFromScaled (850561210164064339/1000000000000000000:ℚ) (7894267301278,7896968810692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3170333339863,3187083466486)⟩,⟨powerIntervalFromScaled (718613735415878597/1000000000000000000:ℚ) (6171126008595,6175438031303), powerIntervalFromScaled (774446206936364339/1000000000000000000:ℚ) (6883909533018,6887630100077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (290094229/535364000:ℚ) (2629541544539,2645703290369), powerIntervalFromScaled (245968079/428291200:ℚ) (2984862460316,3001462544021)⟩,⟨powerIntervalFromScaled (737175827662378597/1000000000000000000:ℚ) (6405365802124,6409495955634), powerIntervalFromScaled (793743512774364339/1000000000000000000:ℚ) (7135918168907,7139403484152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2374082667768,2389794379646), powerIntervalFromScaled (882523/1606092:ℚ) (2710835959803,2727116442621)⟩,⟨powerIntervalFromScaled (783079741193524383/1000000000000000000:ℚ) (6996303745717,6999921011251), powerIntervalFromScaled (417682863335535033/500000000000000000:ℚ) (7689092946595,7692017354763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3170333339863,3187083466486), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543)⟩,⟨powerIntervalFromScaled (700088271301324383/1000000000000000000:ℚ) (5940112170648,5944590965133), powerIntervalFromScaled (377870329730785033/500000000000000000:ℚ) (6642374870673,6646308397844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (245968079/428291200:ℚ) (2984862460316,3001462544021), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (717638245886324383/1000000000000000000:ℚ) (6158892384027,6163213556111), powerIntervalFromScaled (387143873708135033/500000000000000000:ℚ) (6881852026187,6885574459703)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2710835959803,2727116442621), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (110178777192223149/250000000000000000:ℚ) (3021171805137,3026409115681), powerIntervalFromScaled (428303202009962769/500000000000000000:ℚ) (7976364009047,7978974159105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (386838607358412769/500000000000000000:ℚ) (6873926420199,6877656035079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (395611126642812769/500000000000000000:ℚ) (7102830315648,7106347262340)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (374159615570329971/500000000000000000:ℚ) (6547302989489,6551316883364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4082821391871/5000000000000:ℚ) (7437602217029,7440789022788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2267796326323/2500000000000:ℚ) (8672701105597,8674488449050)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22655953002131,22741500694218)⟩,⟨powerIntervalFromScaled (316303180143318643/1000000000000000000:ℚ) (1860957841229,1865491454943), powerIntervalFromScaled (35904249358009299/40000000000000000:ℚ) (8540168525786,8542118905844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961)⟩,⟨powerIntervalFromScaled (403966756756918643/1000000000000000000:ℚ) (2660345747824,2665448080395), powerIntervalFromScaled (38850392080981299/40000000000000000:ℚ) (9582949518708,9583540267744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (1622140643/1070728000:ℚ) (24631353703333,24733887103715)⟩,⟨powerIntervalFromScaled (493821673227818643/1000000000000000000:ℚ) (3567452774499,3572777689605), powerIntervalFromScaled (43873794995997299/40000000000000000:ℚ) (11443541380773,11445777711731)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22655953002131,22741500694218), powerIntervalFromScaled (978180511/642436800:ℚ) (24901026614896,25005937331192)⟩,⟨powerIntervalFromScaled (63778844261819933/100000000000000000:ℚ) (5184010619218,5188941516802), powerIntervalFromScaled (968133872650955381/1000000000000000000:ℚ) (9537928003399,9538580976486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122)⟩,⟨powerIntervalFromScaled (71082298769999933/100000000000000000:ℚ) (6073636200996,6078020155546), powerIntervalFromScaled (1032635132343955381/1000000000000000000:ℚ) (10479596363609,10480307800430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1622140643/1070728000:ℚ) (24631353703333,24733887103715), powerIntervalFromScaled (845802061/535364000:ℚ) (26977672463751,27101334299925)⟩,⟨powerIntervalFromScaled (83532851273839933/100000000000000000:ℚ) (7688592567571,7691517509755), powerIntervalFromScaled (1177673569524255381/1000000000000000000:ℚ) (12694195154238,12698584406162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24901026614896,25005937331192), powerIntervalFromScaled (79676453/50190375:ℚ) (27260870952634,27387148864132)⟩,⟨powerIntervalFromScaled (47397685279809953/62500000000000000:ℚ) (6676071013708,6679975582971), powerIntervalFromScaled (278194606901128077/250000000000000000:ℚ) (11686839810803,11689480060419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648)⟩,⟨powerIntervalFromScaled (51393451700634953/62500000000000000:ℚ) (7513980430099,7517088826190), powerIntervalFromScaled (291724167689028077/250000000000000000:ℚ) (12525100187895,12529187485828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/535364000:ℚ) (26977672463751,27101334299925), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025)⟩,⟨powerIntervalFromScaled (60376721835153703/62500000000000000:ℚ) (9507629210281,9508323886417), powerIntervalFromScaled (333174261498453077/250000000000000000:ℚ) (15203643924736,15212877181472)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27260870952634,27387148864132), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29736303205442,29886015844036)⟩,⟨powerIntervalFromScaled (175953055659315993/200000000000000000:ℚ) (8293338778903,8295584840044), powerIntervalFromScaled (1258597132886458421/1000000000000000000:ℚ) (13986412822123,13993214549401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004)⟩,⟨powerIntervalFromScaled (186676894416875993/200000000000000000:ℚ) (9041981206356,9043298972092), powerIntervalFromScaled (1301087241683258421/1000000000000000000:ℚ) (14680490118729,14688660295527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025), powerIntervalFromScaled (45763277/26768200:ℚ) (32017583105119,32189744155993)⟩,⟨powerIntervalFromScaled (219525328477935993/200000000000000000:ℚ) (11455441037875,11457696951027), powerIntervalFromScaled (1488969964082158421/1000000000000000000:ℚ) (17872751328646,17887797752337)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29736303205442,29886015844036), powerIntervalFromScaled (2164751459/1284873600:ℚ) (31017612658848,31179837299459)⟩,⟨powerIntervalFromScaled (1065977960826888219/1000000000000000000:ℚ) (10976825737374,10978308394670), powerIntervalFromScaled (254630505486521847/200000000000000000:ℚ) (14222984230407,14230246887412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064)⟩,⟨powerIntervalFromScaled (1108059919189788219/1000000000000000000:ℚ) (11614622576301,11617142158209), powerIntervalFromScaled (261871463998621847/200000000000000000:ℚ) (14816805964540,14825250573711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45763277/26768200:ℚ) (32017583105119,32189744155993), powerIntervalFromScaled (3730525639/2141456000:ℚ) (33350480531448,33536111475202)⟩,⟨powerIntervalFromScaled (1294105950794588219/1000000000000000000:ℚ) (14565726251519,14573666808966), powerIntervalFromScaled (301755989001381847/200000000000000000:ℚ) (18220671998217,18236520824315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (31017612658848,31179837299459), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32328113285534,32503389777370)⟩,⟨powerIntervalFromScaled (1130062019813033433/1000000000000000000:ℚ) (11952565231901,11955655028366), powerIntervalFromScaled (1344010641486580667/1000000000000000000:ℚ) (15392282723083,15401905765412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388)⟩,⟨powerIntervalFromScaled (1165912279488333433/1000000000000000000:ℚ) (12509690170252,12513750114520), powerIntervalFromScaled (1373613716088380667/1000000000000000000:ℚ) (15889318466179,15899984507926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3730525639/2141456000:ℚ) (33350480531448,33536111475202), powerIntervalFromScaled (1899994559/1070728000:ℚ) (34712735447928,34912389203733)⟩,⟨powerIntervalFromScaled (1363348807073033433/1000000000000000000:ℚ) (15716408364769,15726708967436), powerIntervalFromScaled (1584910584122880667/1000000000000000000:ℚ) (19577177164474,19596244995217)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32328113285534,32503389777370), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33667899879024,33856775513265)⟩,⟨powerIntervalFromScaled (149291500451877359/125000000000000000:ℚ) (12956972659479,12961837628671), powerIntervalFromScaled (44222017825910359/31250000000000000:ℚ) (16594248360862,16606432216664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237)⟩,⟨powerIntervalFromScaled (152954971229602359/125000000000000000:ℚ) (13423372731434,13429101000856), powerIntervalFromScaled (44930871619572859/31250000000000000:ℚ) (16983683823875,16996724961453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1070728000:ℚ) (34712735447928,34912389203733), powerIntervalFromScaled (3869452597/2141456000:ℚ) (36104440078513,36318676838723)⟩,⟨powerIntervalFromScaled (179099277481802359/125000000000000000:ℚ) (16897706999805,16910557746655), powerIntervalFromScaled (51915459467966609/31250000000000000:ℚ) (20968579511174,20991091043454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33667899879024,33856775513265), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35037065757960,35240095170991)⟩,⟨powerIntervalFromScaled (251756207026410717/200000000000000000:ℚ) (13989394026961,13996201526801), powerIntervalFromScaled (46450822896331089/31250000000000000:ℚ) (17828230828933,17843175281862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816)⟩,⟨powerIntervalFromScaled (256246799628370717/200000000000000000:ℚ) (14354871360514,14362393469691), powerIntervalFromScaled (23466722890079607/15625000000000000:ℚ) (18099078526005,18114645817115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3869452597/2141456000:ℚ) (36104440078513,36318676838723), powerIntervalFromScaled (984729019/535364000:ℚ) (37525685258216,37755072396753)⟩,⟨powerIntervalFromScaled (300487011016190717/200000000000000000:ℚ) (18109007839300,18124598076152), powerIntervalFromScaled (54310126726837339/31250000000000000:ℚ) (22394257288457,22420436515060)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35037065757960,35240095170991), powerIntervalFromScaled (23106247649/12848736000:ℚ) (35732694700532,35943011261253)⟩,⟨powerIntervalFromScaled (679948371952543219/500000000000000000:ℚ) (15658392966252,15668571572986), powerIntervalFromScaled (1486924652591464937/1000000000000000000:ℚ) (17836950038440,17851914449340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35848514089870,36060050088301)⟩,⟨powerIntervalFromScaled (687590554896543219/500000000000000000:ℚ) (15915773175749,15926495370303), powerIntervalFromScaled (1498628535296264937/1000000000000000000:ℚ) (18042120316514,18057556135376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (984729019/535364000:ℚ) (37525685258216,37755072396753), powerIntervalFromScaled (7947295631/4282912000:ℚ) (38247413571336,38484590884119)⟩,⟨powerIntervalFromScaled (804379346965343219/500000000000000000:ℚ) (20008360625088,20028480726617), powerIntervalFromScaled (1741082614878064937/1000000000000000000:ℚ) (22453651826594,22479986772828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (35732694700532,35943011261253), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36435702815767,36653447895380)⟩,⟨powerIntervalFromScaled (1392965445822529311/1000000000000000000:ℚ) (16216906912627,16228272769058), powerIntervalFromScaled (1522022671761450761/1000000000000000000:ℚ) (18454425730345,18470819089067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35848514089870,36060050088301), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506)⟩,⟨powerIntervalFromScaled (1404547384756329311/1000000000000000000:ℚ) (16413970216395,16425761693683), powerIntervalFromScaled (1529906009874050761/1000000000000000000:ℚ) (18594022488281,18610743094261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7947295631/4282912000:ℚ) (38247413571336,38484590884119), powerIntervalFromScaled (801675911/428291200:ℚ) (38976560478414,39221672461877)⟩,⟨powerIntervalFromScaled (1644437332902929311/1000000000000000000:ℚ) (20658931001409,20680664229355), powerIntervalFromScaled (1778845128411150761/1000000000000000000:ℚ) (23167565750065,23195790115689)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36435702815767,36653447895380), powerIntervalFromScaled (23523028523/12848736000:ℚ) (37146101375383,37371417237326)⟩,⟨powerIntervalFromScaled (89129802034222761/62500000000000000:ℚ) (16782269390124,16794865506818), powerIntervalFromScaled (1557171837708057823/1000000000000000000:ℚ) (19079382362279,19097252540312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132)⟩,⟨powerIntervalFromScaled (89617334551785261/62500000000000000:ℚ) (16916343812550,16929235775727), powerIntervalFromScaled (1561153944788657823/1000000000000000000:ℚ) (19150596441947,19168636810001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (801675911/428291200:ℚ) (38976560478414,39221672461877), powerIntervalFromScaled (8086222589/4282912000:ℚ) (39713136962993,39966328986693)⟩,⟨powerIntervalFromScaled (105010162425766511/62500000000000000:ℚ) (21316871869119,21340266771379), powerIntervalFromScaled (1816663012644757823/1000000000000000000:ℚ) (23889528214551,23919695810122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (37146101375383,37371417237326), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (729615068769037231/500000000000000000:ℚ) (17354413178796,17368282474735), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (731585035035987231/500000000000000000:ℚ) (17422806593045,17436829934581), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8086222589/4282912000:ℚ) (39713136962993,39966328986693), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40457153929904,40718572231283)⟩,⟨powerIntervalFromScaled (857966848149537231/500000000000000000:ℚ) (21982118293302,22007223318317), powerIntervalFromScaled (370907077344708001/200000000000000000:ℚ) (24619473423162,24651637967948)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (461763727/1070728000:ℚ) (1598580929520,1612082342739)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (214851361148,218669822307), powerIntervalFromScaled (1663145097/4282912000:ℚ) (1271851350096,1283939161344)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (503890412368058421/1000000000000000000:ℚ) (3674208424154,3679535686423)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1598580929520,1612082342739), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2530296856659,2546297956463)⟩,⟨powerIntervalFromScaled (16813156708816203/62500000000000000:ℚ) (1468892769625,1472975427959), powerIntervalFromScaled (563062046579755381/1000000000000000000:ℚ) (4321208480742,4326458259194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376)⟩,⟨powerIntervalFromScaled (22237582584359953/62500000000000000:ℚ) (2209992309571,2214825236140), powerIntervalFromScaled (633090958286655381/1000000000000000000:ℚ) (5128328536263,5133286687936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1663145097/4282912000:ℚ) (1271851350096,1283939161344), powerIntervalFromScaled (4253796047/8565824000:ℚ) (2174184453672,2189456448531)⟩,⟨powerIntervalFromScaled (19043416133391203/62500000000000000:ℚ) (1762035022562,1766467260685), powerIntervalFromScaled (595735004522155381/1000000000000000000:ℚ) (4692356092978,4697496626291)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2530296856659,2546297956463), powerIntervalFromScaled (499341369/856582400:ℚ) (3083684328925,3100370741250)⟩,⟨powerIntervalFromScaled (410976154607518643/1000000000000000000:ℚ) (2728047544631,2733180331259), powerIntervalFromScaled (34559752201683373/62500000000000000:ℚ) (4208378985740,4213653007821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328)⟩,⟨powerIntervalFromScaled (505035828199718643/1000000000000000000:ℚ) (3686415670808,3691742913007), powerIntervalFromScaled (39970093489227123/62500000000000000:ℚ) (5204601378333,5209521978003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/8565824000:ℚ) (2174184453672,2189456448531), powerIntervalFromScaled (9435097947/17131648000:ℚ) (2724363478725,2740662623545)⟩,⟨powerIntervalFromScaled (446946966378018643/1000000000000000000:ℚ) (3083781798985,3089035956597), powerIntervalFromScaled (36785454720352123/62500000000000000:ℚ) (4610110873697,4615279401101)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3083684328925,3100370741250), powerIntervalFromScaled (919405471/1511616000:ℚ) (3382696357840,3399557253893)⟩,⟨powerIntervalFromScaled (116043422322355219/250000000000000000:ℚ) (3258945311602,3264236942933), powerIntervalFromScaled (133826617645310657/250000000000000000:ℚ) (4013603968432,4018909473304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2409355004883,2425136080664)⟩,⟨powerIntervalFromScaled (140403951653080219/250000000000000000:ℚ) (4305004130146,4310257655170), powerIntervalFromScaled (157304372103385657/250000000000000000:ℚ) (5082556937536,5087536838097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9435097947/17131648000:ℚ) (2724363478725,2740662623545), powerIntervalFromScaled (1164570691/2015488000:ℚ) (3024772342972,3041409071803)⟩,⟨powerIntervalFromScaled (124997126874605219/250000000000000000:ℚ) (3632719971108,3638046861727), powerIntervalFromScaled (142809638900310657/250000000000000000:ℚ) (4413182118741,4418408976298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3382696357840,3399557253893), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (58813408436645121/125000000000000000:ℚ) (3324108926219,3329410980412), powerIntervalFromScaled (21622661149777299/40000000000000000:ℚ) (4071347395274,4076644963714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2409355004883,2425136080664), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458)⟩,⟨powerIntervalFromScaled (71394745596007621/125000000000000000:ℚ) (4412272613108,4417499710996), powerIntervalFromScaled (25516026561605299/40000000000000000:ℚ) (5185343165002,5190273399723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1164570691/2015488000:ℚ) (3024772342972,3041409071803), powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518)⟩,⟨powerIntervalFromScaled (63245302470257621/125000000000000000:ℚ) (3696300142908,3701627325988), powerIntervalFromScaled (23054357209249299/40000000000000000:ℚ) (4471089004978,4476300005187)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4025929636009,4042767079984)⟩,⟨powerIntervalFromScaled (236414270610120029/500000000000000000:ℚ) (3348093266016,3353398689076), powerIntervalFromScaled (541822828445537229/1000000000000000000:ℚ) (4085177141066,4090472632185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738)⟩,⟨powerIntervalFromScaled (288254949922420029/500000000000000000:ℚ) (4472799948091,4478010463201), powerIntervalFromScaled (642407408734337229/1000000000000000000:ℚ) (5238946577737,5243849738648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518), powerIntervalFromScaled (21652713453/34263296000:ℚ) (3676963808034,3693877792834)⟩,⟨powerIntervalFromScaled (253858734967620029/500000000000000000:ℚ) (3715045114539,3720372080543), powerIntervalFromScaled (577271087064837229/1000000000000000000:ℚ) (4481429649974,4486637703901)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4025929636009,4042767079984), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4196236226422,4212985157290)⟩,⟨powerIntervalFromScaled (488554152676151899/1000000000000000000:ℚ) (3512000026746,3517321906844), powerIntervalFromScaled (262152838176018937/500000000000000000:ℚ) (3893685360884,3899003487311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3144964848519,3161697460256)⟩,⟨powerIntervalFromScaled (593682922379551899/1000000000000000000:ℚ) (4668762881211,4673911659944), powerIntervalFromScaled (313981861540718937/500000000000000000:ℚ) (5067769335897,5072756135788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21652713453/34263296000:ℚ) (3676963808034,3693877792834), powerIntervalFromScaled (44232932759/68526592000:ℚ) (3850816207471,3867710193055)⟩,⟨powerIntervalFromScaled (523081649099651899/1000000000000000000:ℚ) (3880413459863,3885732657682), powerIntervalFromScaled (279601129574768937/500000000000000000:ℚ) (4278004424233,4283263995630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4196236226422,4212985157290), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4370368572964,4386994240502)⟩,⟨powerIntervalFromScaled (486603469560692873/1000000000000000000:ℚ) (3491534259264,3496854700181), powerIntervalFromScaled (8157227252621493/15625000000000000:ℚ) (3869374405340,3874694444277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3144964848519,3161697460256), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051)⟩,⟨powerIntervalFromScaled (593133758505792873/1000000000000000000:ℚ) (4662455397176,4667606351084), powerIntervalFromScaled (19599677561189861/31250000000000000:ℚ) (5058646655585,5063637680654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44232932759/68526592000:ℚ) (3850816207471,3867710193055), powerIntervalFromScaled (11290109653/17131648000:ℚ) (4029024034424,4045860160642)⟩,⟨powerIntervalFromScaled (520716877546692873/1000000000000000000:ℚ) (3854813207701,3860134286402), powerIntervalFromScaled (17393892064464861/31250000000000000:ℚ) (4249004455460,4254270246528)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4370368572964,4386994240502), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4548339541639,4564806369359)⟩,⟨powerIntervalFromScaled (483661502762036277/1000000000000000000:ℚ) (3460739818752,3466057766705), powerIntervalFromScaled (259413272297491929/500000000000000000:ℚ) (3834387559091,3839709962128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3469063416877,3485951634890)⟩,⟨powerIntervalFromScaled (591546976208936277/1000000000000000000:ℚ) (4644245352800,4649402517237), powerIntervalFromScaled (312688513985041929/500000000000000000:ℚ) (5037303411831,5042304229011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/17131648000:ℚ) (4029024034424,4045860160642), powerIntervalFromScaled (9217588893/13705318400:ℚ) (4211603589252,4228342954986)⟩,⟨powerIntervalFromScaled (517307844199336277/1000000000000000000:ℚ) (3818002338842,3823325690480), powerIntervalFromScaled (276480499224491929/500000000000000000:ℚ) (4208434166588,4213708177873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4548339541639,4564806369359), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4730161804941,4746433400322)⟩,⟨powerIntervalFromScaled (239865350606335021/500000000000000000:ℚ) (3419729527776,3425043539421), powerIntervalFromScaled (514600373780725311/1000000000000000000:ℚ) (3788846480436,3794171268125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3469063416877,3485951634890), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864)⟩,⟨powerIntervalFromScaled (294462296829235021/500000000000000000:ℚ) (4614200000548,4619367185952), powerIntervalFromScaled (622527986256925311/1000000000000000000:ℚ) (5003814731972,5008830649650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9217588893/13705318400:ℚ) (4211603589252,4228342954986), powerIntervalFromScaled (23507725159/34263296000:ℚ) (4398570900037,4415173577503)⟩,⟨powerIntervalFromScaled (256428341747285021/500000000000000000:ℚ) (3770106619019,3775432158490), powerIntervalFromScaled (548273969019425311/1000000000000000000:ℚ) (4156425835392,4161709556041)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4730161804941,4746433400322), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4915847848191,4931887012614)⟩,⟨powerIntervalFromScaled (118703410249331503/250000000000000000:ℚ) (3368647217786,3373955329955), powerIntervalFromScaled (509386870128529533/1000000000000000000:ℚ) (3732903026688,3738229658578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3810433843784,3827335745546)⟩,⟨powerIntervalFromScaled (146317191926031503/250000000000000000:ℚ) (4572417017806,4577597668156), powerIntervalFromScaled (618644936991629533/1000000000000000000:ℚ) (4958285592653,4963321519648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23507725159/34263296000:ℚ) (4398570900037,4415173577503), powerIntervalFromScaled (47942956171/68526592000:ℚ) (4589941732472,4606366781060)⟩,⟨powerIntervalFromScaled (126841416038181503/250000000000000000:ℚ) (3711285224586,3716612245126), powerIntervalFromScaled (542545960618929533/1000000000000000000:ℚ) (4093144315170,4098438578799)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4915847848191,4931887012614), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5105409975572,5121178713964)⟩,⟨powerIntervalFromScaled (468913032319555743/1000000000000000000:ℚ) (3307668183877,3312967784212), powerIntervalFromScaled (251594511207614671/500000000000000000:ℚ) (3666739682870,3672066928493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3810433843784,3827335745546), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414)⟩,⟨powerIntervalFromScaled (580581800274555743/1000000000000000000:ℚ) (4519024711412,4524221763373), powerIntervalFromScaled (306865211427964671/500000000000000000:ℚ) (4900851021286,4905911326567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47942956171/68526592000:ℚ) (4589941732472,4606366781060), powerIntervalFromScaled (6108807753/8565824000:ℚ) (4785731599215,4801937078877)⟩,⟨powerIntervalFromScaled (500837195828255743/1000000000000000000:ℚ) (3641731312227,3647058341591), powerIntervalFromScaled (267889816993564671/500000000000000000:ℚ) (4018787564241,4024092405516)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5105409975572,5121178713964), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5496210827858,5511321589730)⟩,⟨powerIntervalFromScaled (3455715257532971/7812500000000000:ℚ) (3037372899741,3042614748231), powerIntervalFromScaled (126799522980642929/250000000000000000:ℚ) (3709494735063,3714821779637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019)⟩,⟨powerIntervalFromScaled (17383851341728759/31250000000000000:ℚ) (4245421865173,4250688404771), powerIntervalFromScaled (154743817644242929/250000000000000000:ℚ) (4962153675424,4967187925886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6108807753/8565824000:ℚ) (4785731599215,4801937078877), powerIntervalFromScaled (5072547373/6852659200:ℚ) (5190629273645,5206265862013)⟩,⟨powerIntervalFromScaled (14776160179247509/31250000000000000:ℚ) (3348182065615,3353487500686), powerIntervalFromScaled (134791482389567929/250000000000000000:ℚ) (4055946607535,4061246409277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5496210827858,5511321589730), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5902659383470,5916950860356)⟩,⟨powerIntervalFromScaled (212431805906970643/500000000000000000:ℚ) (2863755651425,2868942217552), powerIntervalFromScaled (488746025053479289/1000000000000000000:ℚ) (3514015110409,3519337122860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868)⟩,⟨powerIntervalFromScaled (270451602031370643/500000000000000000:ℚ) (4075052172773,4080349191386), powerIntervalFromScaled (602850410235479289/1000000000000000000:ℚ) (4774453237624,4779563747482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/6852659200:ℚ) (5190629273645,5206265862013), powerIntervalFromScaled (13145121359/17131648000:ℚ) (5613383288332,5628271548707)⟩,⟨powerIntervalFromScaled (226865771489420643/500000000000000000:ℚ) (3152403611021,3157674121172), powerIntervalFromScaled (519304180474779289/1000000000000000000:ℚ) (3839545334049,3844867417497)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5902659383470,5916950860356), powerIntervalFromScaled (536919011/642436800:ℚ) (6762867046265,6775011954171)⟩,⟨powerIntervalFromScaled (359820886647378597/1000000000000000000:ℚ) (2246559244796,2251418672175), powerIntervalFromScaled (241254027550435033/500000000000000000:ℚ) (3448689846750,3454006711445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433)⟩,⟨powerIntervalFromScaled (479439671521178597/1000000000000000000:ℚ) (3416699334323,3422013026986), powerIntervalFromScaled (299372237874485033/500000000000000000:ℚ) (4727024375535,4732152481795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13145121359/17131648000:ℚ) (5613383288332,5628271548707), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6512920378167,6525743635090)⟩,⟨powerIntervalFromScaled (384747718555478597/1000000000000000000:ℚ) (2477495898459,2482503326836), powerIntervalFromScaled (255717832307335033/500000000000000000:ℚ) (3754856280110,3760182331929)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6762867046265,6775011954171), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225701647686862769/500000000000000000:ℚ) (3128801150644,3134066282683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (285652980660112769/500000000000000000:ℚ) (4413942869543,4419169525869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6512920378167,6525743635090), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (238198981091762769/500000000000000000:ℚ) (3385079908190,3390390039662)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2356527034761/5000000000000:ℚ) (3332349489245,3337652729069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (706156523007/2000000000000:ℚ) (2185327808481,2190142366250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (5373168509/4282912000:ℚ) (16357847004873,16394986183323)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5118086183323/10000000000000:ℚ) (3758856922518,3764182848590)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522), powerIntervalFromScaled (574496653/428291200:ℚ) (18913849248473,18969479158867)⟩,⟨powerIntervalFromScaled (5213125426706567/15625000000000000:ℚ) (2011827122028,2016500803900), powerIntervalFromScaled (357170954667285033/500000000000000000:ℚ) (6117609707431,6121961494562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035), powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220)⟩,⟨powerIntervalFromScaled (3377935875275317/15625000000000000:ℚ) (1067338203687,1070799481917), powerIntervalFromScaled (302878518184935033/500000000000000000:ℚ) (4808118699367,4813216305163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5373168509/4282912000:ℚ) (16357847004873,16394986183323), powerIntervalFromScaled (11673842871/8565824000:ℚ) (19576948200577,19637646532034)⟩,⟨powerIntervalFromScaled (11683387888266259/31250000000000000:ℚ) (2375827926754,2380774221000), powerIntervalFromScaled (390579323325635033/500000000000000000:ℚ) (6971244657539,6974885182496)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18913849248473,18969479158867), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20495112049944,20562999904368)⟩,⟨powerIntervalFromScaled (576147064545236277/1000000000000000000:ℚ) (4468688273137,4473899952424), powerIntervalFromScaled (397846898835564671/500000000000000000:ℚ) (7161546064978,7165006727894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19480012047746,19539962849566)⟩,⟨powerIntervalFromScaled (468362834473336277/1000000000000000000:ℚ) (3302000174081,3307298901054), powerIntervalFromScaled (346695046095464671/500000000000000000:ℚ) (5857272568424,5861808026973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11673842871/8565824000:ℚ) (19576948200577,19637646532034), powerIntervalFromScaled (4855038319/3426329600:ℚ) (21303886847879,21378266270496)⟩,⟨powerIntervalFromScaled (642456959755636277/1000000000000000000:ℚ) (5239536905606,5244439763925), powerIntervalFromScaled (438610217141964671/500000000000000000:ℚ) (8258317372968,8260604533867)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20495112049944,20562999904368), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875)⟩,⟨powerIntervalFromScaled (335618227106520029/500000000000000000:ℚ) (5585919528951,5590628603636), powerIntervalFromScaled (28404303606171111/31250000000000000:ℚ) (8698120620987,8699876358371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19480012047746,19539962849566), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782)⟩,⟨powerIntervalFromScaled (284863226996620029/500000000000000000:ℚ) (4396127196304,4401358515316), powerIntervalFromScaled (12717255812315243/15625000000000000:ℚ) (7402236524048,7405459252789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4855038319/3426329600:ℚ) (21303886847879,21378266270496), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133)⟩,⟨powerIntervalFromScaled (376056967003270029/500000000000000000:ℚ) (6595860847424,6599833941669), powerIntervalFromScaled (31444463688227361/31250000000000000:ℚ) (10090902920736,10091035250450)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875), powerIntervalFromScaled (443741869/302323200:ℚ) (22995872041634,23084287403510)⟩,⟨powerIntervalFromScaled (100124511106945121/125000000000000000:ℚ) (7231367607333,7234760435301), powerIntervalFromScaled (37275396195177299/40000000000000000:ℚ) (9020767935050,9022113274392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22093198178500,22174050555166)⟩,⟨powerIntervalFromScaled (88341905592220121/125000000000000000:ℚ) (6022680359497,6027101013125), powerIntervalFromScaled (33634448801801299/40000000000000000:ℚ) (7763098055511,7765942967040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133), powerIntervalFromScaled (3019582397/2015488000:ℚ) (24042502504512,24139892771211)⟩,⟨powerIntervalFromScaled (112183907562282621/125000000000000000:ℚ) (8538292609661,8540245276174), powerIntervalFromScaled (41497817665981299/40000000000000000:ℚ) (10550882431154,10551702369698)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22995872041634,23084287403510), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23864031053144,23959875681936)⟩,⟨powerIntervalFromScaled (212084154710530219/250000000000000000:ℚ) (7864123772062,7866858516911), powerIntervalFromScaled (246070617916835657/250000000000000000:ℚ) (9771227604495,9771554839695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22093198178500,22174050555166), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096)⟩,⟨powerIntervalFromScaled (189517308132180219/250000000000000000:ℚ) (6672293937189,6676201764669), powerIntervalFromScaled (224379980020835657/250000000000000000:ℚ) (8538968885449,8540920727754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3019582397/2015488000:ℚ) (24042502504512,24139892771211), powerIntervalFromScaled (26130203301/17131648000:ℚ) (24995147981091,25100891633219)⟩,⟨powerIntervalFromScaled (238249916282480219/250000000000000000:ℚ) (9320904744654,9321853330376), powerIntervalFromScaled (274596016698910657/250000000000000000:ℚ) (11466973865938,11469248774748)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23864031053144,23959875681936), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24304621456459,24404292934833)⟩,⟨powerIntervalFromScaled (915331578818201043/1000000000000000000:ℚ) (8787648160693,8789291728636), powerIntervalFromScaled (61939688398508373/62500000000000000:ℚ) (9869307809330,9869495688329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096), powerIntervalFromScaled (304574729267/205579776000:ℚ) (23466496111488,23558920289108)⟩,⟨powerIntervalFromScaled (829305264822101043/1000000000000000000:ℚ) (7607739459871,7610750069912), powerIntervalFromScaled (56656109362727123/62500000000000000:ℚ) (8664032293321,8665830390778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26130203301/17131648000:ℚ) (24995147981091,25100891633219), powerIntervalFromScaled (105448319057/68526592000:ℚ) (25478962769426,25589013856804)⟩,⟨powerIntervalFromScaled (1028443271612901043/1000000000000000000:ℚ) (10417599417795,10418217063530), powerIntervalFromScaled (69344194160827123/62500000000000000:ℚ) (11636756952881,11639313450012)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24304621456459,24404292934833), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24749560777315,24853134557639)⟩,⟨powerIntervalFromScaled (938932859955392849/1000000000000000000:ℚ) (9120606661261,9121821601431), powerIntervalFromScaled (1016118394552484221/1000000000000000000:ℚ) (10235988238902,10236334230771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304574729267/205579776000:ℚ) (23466496111488,23558920289108), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639)⟩,⟨powerIntervalFromScaled (855120325458292849/1000000000000000000:ℚ) (7956157501625,7958790251810), powerIntervalFromScaled (933869783152484221/1000000000000000000:ℚ) (9048849909938,9050158732118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105448319057/68526592000:ℚ) (25478962769426,25589013856804), powerIntervalFromScaled (10637582491/6852659200:ℚ) (25967782291075,26082228751533)⟩,⟨powerIntervalFromScaled (1056366991252092849/1000000000000000000:ℚ) (10832758280455,10834014053130), powerIntervalFromScaled (1139027813941884221/1000000000000000000:ℚ) (12091147183948,12094474844119)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24749560777315,24853134557639), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25198855200856,25306407213230)⟩,⟨powerIntervalFromScaled (24058233022698621/25000000000000000:ℚ) (9454505002454,9455272461317), powerIntervalFromScaled (520501591770147303/500000000000000000:ℚ) (10603703821330,10604604608385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24406877932656,24507442916401)⟩,⟨powerIntervalFromScaled (22019823296218621/25000000000000000:ℚ) (8307494294542,8309723682609), powerIntervalFromScaled (480553376928697303/500000000000000000:ℚ) (9436963769486,9437755166072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10637582491/6852659200:ℚ) (25967782291075,26082228751533), powerIntervalFromScaled (107303330763/68526592000:ℚ) (26461614002483,26580544351538)⟩,⟨powerIntervalFromScaled (27103786807098621/25000000000000000:ℚ) (11250874431373,11252796220580), powerIntervalFromScaled (584208448685547303/500000000000000000:ℚ) (12548910083191,12553039699161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25198855200856,25306407213230), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25652510869634,25764117519152)⟩,⟨powerIntervalFromScaled (985518748818118643/1000000000000000000:ℚ) (9789161324705,9789463184831), powerIntervalFromScaled (532843477535980901/500000000000000000:ℚ) (10972454810375,10973930543565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24406877932656,24507442916401), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814)⟩,⟨powerIntervalFromScaled (906321021998118643/1000000000000000000:ℚ) (8661564900850,8663366056915), powerIntervalFromScaled (494103198219080901/500000000000000000:ℚ) (9828184726936,9828431207502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107303330763/68526592000:ℚ) (26461614002483,26580544351538), powerIntervalFromScaled (13528854577/8565824000:ℚ) (26960465306324,27083968633712)⟩,⟨powerIntervalFromScaled (1111794628980818643/1000000000000000000:ℚ) (11671771063703,11674386081350), powerIntervalFromScaled (598836033263980901/500000000000000000:ℚ) (13009863696468,13014825357020)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25652510869634,25764117519152), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26110533884249,26226272048297)⟩,⟨powerIntervalFromScaled (1008498986210921219/1000000000000000000:ℚ) (10124217335585,10124398460093), powerIntervalFromScaled (1090167344361455381/1000000000000000000:ℚ) (11342058160936,11344128221763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25367211324629,25476263658005)⟩,⟨powerIntervalFromScaled (931702587792821219/1000000000000000000:ℚ) (9018189901555,9019538586988), powerIntervalFromScaled (1015166505332255381/1000000000000000000:ℚ) (10222003667473,10222328934096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13528854577/8565824000:ℚ) (26960465306324,27083968633712), powerIntervalFromScaled (109158342469/68526592000:ℚ) (27464343552354,27592509518609)⟩,⟨powerIntervalFromScaled (1139294429879921219/1000000000000000000:ℚ) (12095275882991,12098610665212), powerIntervalFromScaled (1226791091392655381/1000000000000000000:ℚ) (13473830465903,13479653557092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26110533884249,26226272048297), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26572930303975,26692877329568)⟩,⟨powerIntervalFromScaled (1031267928355708547/1000000000000000000:ℚ) (10459362926269,10460043694592), powerIntervalFromScaled (278610511280949857/250000000000000000:ℚ) (11712335182965,11715018187693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25367211324629,25476263658005), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778)⟩,⟨powerIntervalFromScaled (956935672393708547/1000000000000000000:ℚ) (9377195040532,9378067646472), powerIntervalFromScaled (260496232986199857/250000000000000000:ℚ) (10618294324673,10619217511371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109158342469/68526592000:ℚ) (27464343552354,27592509518609), powerIntervalFromScaled (55042924161/34263296000:ℚ) (27973256038231,28106174871313)⟩,⟨powerIntervalFromScaled (1166648895166208547/1000000000000000000:ℚ) (12521220857217,12525301266522), powerIntervalFromScaled (313942949824574857/250000000000000000:ℚ) (13940636993918,13947350200582)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26572930303975,26692877329568), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26805770423130,26927851030664)⟩,⟨powerIntervalFromScaled (532873523028781099/500000000000000000:ℚ) (10973357336374,10974834499073), powerIntervalFromScaled (278724981254724547/250000000000000000:ℚ) (11719355377150,11722050168724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778), powerIntervalFromScaled (639757151683/411159552000:ℚ) (26100590963593,26216239040209)⟩,⟨powerIntervalFromScaled (496970946527981099/500000000000000000:ℚ) (9911625055047,9911752372284), powerIntervalFromScaled (260934681493349547/250000000000000000:ℚ) (10644374475886,10645337773839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55042924161/34263296000:ℚ) (27973256038231,28106174871313), powerIntervalFromScaled (13005835441/8061952000:ℚ) (28229602387585,28364931665977)⟩,⟨powerIntervalFromScaled (602889809741581099/500000000000000000:ℚ) (13138530999484,13143729180710), powerIntervalFromScaled (314651997137549547/250000000000000000:ℚ) (13986588795704,13993390863698)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26805770423130,26927851030664), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27039706147377,27163939848527)⟩,⟨powerIntervalFromScaled (53855376636386631/50000000000000000:ℚ) (11144402743537,11146152759892), powerIntervalFromScaled (281685761981986393/250000000000000000:ℚ) (11901392307056,11904394857933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (639757151683/411159552000:ℚ) (26100590963593,26216239040209), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26347556702381,26465447599563)⟩,⟨powerIntervalFromScaled (50329479338701631/50000000000000000:ℚ) (10096268435931,10096408613611), powerIntervalFromScaled (264223455757886393/250000000000000000:ℚ) (10840639918579,10841908032077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13005835441/8061952000:ℚ) (28229602387585,28364931665977), powerIntervalFromScaled (4440534167/2741063680:ℚ) (28487210010328,28624972502300)⟩,⟨powerIntervalFromScaled (60974536458661631/50000000000000000:ℚ) (13357030771494,13362634788228), powerIntervalFromScaled (318211578326311393/250000000000000000:ℚ) (14217994441394,14225247317102)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27039706147377,27163939848527), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27274738222771,27401144587182)⟩,⟨powerIntervalFromScaled (136051781813070561/125000000000000000:ℚ) (11315462349303,11317489053037), powerIntervalFromScaled (142316660740113953/125000000000000000:ℚ) (12083490310711,12086804768112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26347556702381,26465447599563), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26595776915513,26715932872798)⟩,⟨powerIntervalFromScaled (127399913750620561/125000000000000000:ℚ) (10281292350674,10281705673823), powerIntervalFromScaled (133751514310313953/125000000000000000:ℚ) (11037475366815,11039054361141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4440534167/2741063680:ℚ) (28487210010328,28624972502300), powerIntervalFromScaled (222954214203/137053184000:ℚ) (28746079804370,28886298348195)⟩,⟨powerIntervalFromScaled (154145580099958061/125000000000000000:ℚ) (13576063006662,13582079056423), powerIntervalFromScaled (160881082752776453/125000000000000000:ℚ) (14450001371247,14457711716107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27274738222771,27401144587182), powerIntervalFromScaled (819326371/513949440:ℚ) (27510867392901,27639466048027)⟩,⟨powerIntervalFromScaled (109966696468219933/100000000000000000:ℚ) (11486516073247,11488823208347), powerIntervalFromScaled (1150270372495050171/1000000000000000000:ℚ) (12265628641935,12269259060035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26595776915513,26715932872798), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342)⟩,⟨powerIntervalFromScaled (103177083395639933/100000000000000000:ℚ) (10466804064762,10467496105269), powerIntervalFromScaled (1083093353026550171/1000000000000000000:ℚ) (11234860265835,11236756125292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (222954214203/137053184000:ℚ) (28746079804370,28886298348195), powerIntervalFromScaled (27985215007/17131648000:ℚ) (29006212664518,29148910168267)⟩,⟨powerIntervalFromScaled (124680112284209933/100000000000000000:ℚ) (13795608062737,13802042259114), powerIntervalFromScaled (1301214784519050171/1000000000000000000:ℚ) (14682589399831,14690763789031)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27510867392901,27639466048027), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27748094398899,27878905029846)⟩,⟨powerIntervalFromScaled (1110865419359143969/1000000000000000000:ℚ) (11657544066625,11660135287695), powerIntervalFromScaled (290488511043978077/250000000000000000:ℚ) (12447786784302,12451737124551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342), powerIntervalFromScaled (650887221919/411159552000:ℚ) (27095984449009,27220737531113)⟩,⟨powerIntervalFromScaled (1044303932555343969/1000000000000000000:ℚ) (10652783781115,10653760032358), powerIntervalFromScaled (274034323575653077/250000000000000000:ℚ) (11432774311541,11434992939580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27985215007/17131648000:ℚ) (29006212664518,29148910168267), powerIntervalFromScaled (224809225909/137053184000:ℚ) (29267609482489,29412808923833)⟩,⟨powerIntervalFromScaled (1260399946520843969/1000000000000000000:ℚ) (14015646515283,14022504888106), powerIntervalFromScaled (328836108393653077/250000000000000000:ℚ) (14915738557206,14924383479832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27748094398899,27878905029846), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27986419979466,28119462328833)⟩,⟨powerIntervalFromScaled (224401875475158869/200000000000000000:ℚ) (11828526707389,11831405579999), powerIntervalFromScaled (234716808090259123/200000000000000000:ℚ) (12629944446309,12634218577753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (27095984449009,27220737531113), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552)⟩,⟨powerIntervalFromScaled (211359676477358869/200000000000000000:ℚ) (10839211950316,10840477827329), powerIntervalFromScaled (221828739364639123/200000000000000000:ℚ) (11631197443754,11633744663108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (224809225909/137053184000:ℚ) (29267609482489,29412808923833), powerIntervalFromScaled (112868365881/68526592000:ℚ) (29530271146945,29677995572951)⟩,⟨powerIntervalFromScaled (254792177146958869/200000000000000000:ℚ) (14236159152441,14243447647970), powerIntervalFromScaled (265887472972619123/200000000000000000:ℚ) (15149429083861,15158550943044)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27986419979466,28119462328833), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28225844870883,28361138738605)⟩,⟨powerIntervalFromScaled (566549300128239281/500000000000000000:ℚ) (11999444595430,12002614596478), powerIntervalFromScaled (74072506481632701/62500000000000000:ℚ) (12812081556704,12816683256317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27601220899691,27730660920647)⟩,⟨powerIntervalFromScaled (534626981318039281/500000000000000000:ℚ) (11026069263950,11027630103593), powerIntervalFromScaled (70132020119395201/62500000000000000:ℚ) (11830109839755,11832991392581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112868365881/68526592000:ℚ) (29530271146945,29677995572951), powerIntervalFromScaled (45332847523/27410636800:ℚ) (29794198543505,29944471070444)⟩,⟨powerIntervalFromScaled (643741858502189281/500000000000000000:ℚ) (14457126969957,14464851451066), powerIntervalFromScaled (83968333555626451/62500000000000000:ℚ) (15383641425828,15393246538902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28225844870883,28361138738605), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28466369807033,28603935050226)⟩,⟨powerIntervalFromScaled (572066426075394659/500000000000000000:ℚ) (12170278547969,12173743066045), powerIntervalFromScaled (47867279166440661/40000000000000000:ℚ) (12994178260033,12999111213047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27601220899691,27730660920647), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962)⟩,⟨powerIntervalFromScaled (540835227515794659/500000000000000000:ℚ) (11213336648209,11215197709346), powerIntervalFromScaled (45401717345384661/40000000000000000:ℚ) (12029491908118,12032713456147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45332847523/27410636800:ℚ) (29794198543505,29944471070444), powerIntervalFromScaled (56897935867/34263296000:ℚ) (30059392554775,30212236367922)⟩,⟨powerIntervalFromScaled (650484109706494659/500000000000000000:ℚ) (14678531166341,14686697412713), powerIntervalFromScaled (54300484437224661/40000000000000000:ℚ) (15618356230005,15628450828663)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28466369807033,28603935050226), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28707995519415,28847852052222)⟩,⟨powerIntervalFromScaled (28877797494470889/25000000000000000:ℚ) (12341009595165,12344771930914), powerIntervalFromScaled (9665195318486059/8000000000000000:ℚ) (13176214912309,13181482712558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28111493551296,28245710891661)⟩,⟨powerIntervalFromScaled (27351191094760889/25000000000000000:ℚ) (11400995257797,11403161721475), powerIntervalFromScaled (9183482390037259/8000000000000000:ℚ) (12229324282790,12232891407477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56897935867/34263296000:ℚ) (30059392554775,30212236367922), powerIntervalFromScaled (228519249321/137053184000:ℚ) (30325854060369,30481292413809)⟩,⟨powerIntervalFromScaled (32860354363825889/25000000000000000:ℚ) (14900353138268,14908966846586), powerIntervalFromScaled (10971947607755659/8000000000000000:ℚ) (15853554339633,15864144570096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28707995519415,28847852052222), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28950722737163,29092890530598)⟩,⟨powerIntervalFromScaled (583017756188241761/500000000000000000:ℚ) (12511618975853,12515682342353), powerIntervalFromScaled (304890540341667881/250000000000000000:ℚ) (13358172076889,13363778227151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28111493551296,28245710891661), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537)⟩,⟨powerIntervalFromScaled (553192657782291761/500000000000000000:ℚ) (11589026470069,11591503439709), powerIntervalFromScaled (290197296665142881/250000000000000000:ℚ) (12429587817449,12433506020136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (228519249321/137053184000:ℚ) (30325854060369,30481292413809), powerIntervalFromScaled (114723377587/68526592000:ℚ) (30593583936930,30751640153364)⟩,⟨powerIntervalFromScaled (663910683235941761/500000000000000000:ℚ) (15122574476120,15131641260270), powerIntervalFromScaled (346359280910817881/250000000000000000:ℚ) (16089216789977,16100308713158)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28950722737163,29092890530598), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29194552187062,29339051268859)⟩,⟨powerIntervalFromScaled (23538069232873829/20000000000000000:ℚ) (12682088133475,12686455656609), powerIntervalFromScaled (1230919972199412161/1000000000000000000:ℚ) (13540030520482,13545978432826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28626809636488,28765895240033)⟩,⟨powerIntervalFromScaled (22373665187799829/20000000000000000:ℚ) (11777411879452,11780204381038), powerIntervalFromScaled (1173604369316812161/1000000000000000000:ℚ) (12630263580062,12634538282140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114723377587/68526592000:ℚ) (30593583936930,30751640153364), powerIntervalFromScaled (230374261027/137053184000:ℚ) (30862583058153,31023280528704)⟩,⟨powerIntervalFromScaled (26823791632407829/20000000000000000:ℚ) (15345176959709,15354702350981), powerIntervalFromScaled (1399342898183912161/1000000000000000000:ℚ) (16325324804130,16336924395811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29194552187062,29339051268859), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025)⟩,⟨powerIntervalFromScaled (74232220105847453/62500000000000000:ℚ) (12852398712144,12857073430981), powerIntervalFromScaled (49688904131367527/40000000000000000:ℚ) (13721771209303,13728064205447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28626809636488,28765895240033), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274)⟩,⟨powerIntervalFromScaled (70683829164759953/62500000000000000:ℚ) (11966133292069,11969246274346), powerIntervalFromScaled (47455224848363527/40000000000000000:ℚ) (12831332847705,12835969390783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230374261027/137053184000:ℚ) (30862583058153,31023280528704), powerIntervalFromScaled (1445636043/856582400:ℚ) (31132852294805,31296214478830)⟩,⟨powerIntervalFromScaled (84657413050166203/62500000000000000:ℚ) (15568142554163,15578132001458), powerIntervalFromScaled (56528421854587527/40000000000000000:ℚ) (16561859789008,16573972940016)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29685520678810,29834742646651)⟩,⟨powerIntervalFromScaled (1198471469003395197/1000000000000000000:ℚ) (13022532552861,13027517420040), powerIntervalFromScaled (1253469813147958421/1000000000000000000:ℚ) (13903375305394,13910016617058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29147176337642,29291221708085)⟩,⟨powerIntervalFromScaled (1143159130958395197/1000000000000000000:ℚ) (12155172720609,12158611055285), powerIntervalFromScaled (1199117719291358421/1000000000000000000:ℚ) (13032777101566,13037780747646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1445636043/856582400:ℚ) (31132852294805,31296214478830), powerIntervalFromScaled (232229272733/137053184000:ℚ) (31404392514751,31570442939648)⟩,⟨powerIntervalFromScaled (1367808239127395197/1000000000000000000:ℚ) (15791453405953,15801912275992), powerIntervalFromScaled (1427039842447658421/1000000000000000000:ℚ) (16798803331478,16811435847863)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (195/256:ℚ) (5524746155803,5539803775555)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29685520678810,29834742646651), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29808952825999,29959368120890)⟩,⟨powerIntervalFromScaled (243228787183087641/200000000000000000:ℚ) (13303591891761,13309096169916), powerIntervalFromScaled (626085345410914069/500000000000000000:ℚ) (13882360577486,13888961405959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29147176337642,29291221708085), powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29278058008633,29423357683568)⟩,⟨powerIntervalFromScaled (232461900359727641/200000000000000000:ℚ) (12453341887308,12457302045012), powerIntervalFromScaled (599284823544814069/500000000000000000:ℚ) (13024088737415,13029076456425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232229272733/137053184000:ℚ) (31404392514751,31570442939648), powerIntervalFromScaled (465386051319/274106368000:ℚ) (31540639513877,31708042903196)⟩,⟨powerIntervalFromScaled (277606223901907641/200000000000000000:ℚ) (16133178480696,16144364549231), powerIntervalFromScaled (713519084526214069/500000000000000000:ℚ) (16798774596473,16811407049576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5524746155803,5539803775555), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29808952825999,29959368120890), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29932661162633,30084274840841)⟩,⟨powerIntervalFromScaled (244302859417139519/200000000000000000:ℚ) (13389374124405,13395038657793), powerIntervalFromScaled (1257717384840351493/1000000000000000000:ℚ) (13972154155931,13978928286654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29278058008633,29423357683568), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022)⟩,⟨powerIntervalFromScaled (233684963069819519/200000000000000000:ℚ) (12549034132335,12553163968952), powerIntervalFromScaled (1204871464958451493/1000000000000000000:ℚ) (13124098743953,13129270303887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (465386051319/274106368000:ℚ) (31540639513877,31708042903196), powerIntervalFromScaled (116578389293/68526592000:ℚ) (31677204582970,31845966843990)⟩,⟨powerIntervalFromScaled (278936593174699519/200000000000000000:ℚ) (16246082720826,16257511373376), powerIntervalFromScaled (1433886585155251493/1000000000000000000:ℚ) (16916502695366,16929395010049)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (197/256:ℚ) (5649021773175,5663840127041)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29932661162633,30084274840841), powerIntervalFromScaled (341373239077/205579776000:ℚ) (30056645778336,30209462903140)⟩,⟨powerIntervalFromScaled (1226870528977013471/1000000000000000000:ℚ) (13475103158653,13480928645078), powerIntervalFromScaled (315812516413553379/250000000000000000:ℚ) (14061902027351,14068850209351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022), powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29540770122929,29688595702885)⟩,⟨powerIntervalFromScaled (1174530002727213471/1000000000000000000:ℚ) (12644797370328,12649098072251), powerIntervalFromScaled (302790836407178379/250000000000000000:ℚ) (13224190713455,13229547372795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116578389293/68526592000:ℚ) (31677204582970,31845966843990), powerIntervalFromScaled (18689642521/10964254720:ℚ) (31814087829704,31984214878158)⟩,⟨powerIntervalFromScaled (1401324871010713471/1000000000000000000:ℚ) (16359064955596,16370737500442), powerIntervalFromScaled (360181315789003379/250000000000000000:ℚ) (17034321052472,17047474619271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5649021773175,5663840127041), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (30056645778336,30209462903140), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30180906762589,30334932404267)⟩,⟨powerIntervalFromScaled (19253321944027797/15625000000000000:ℚ) (13560776789159,13566763915710), powerIntervalFromScaled (50750748163501137/40000000000000000:ℚ) (14151601914642,14158724885892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29540770122929,29688595702885), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394)⟩,⟨powerIntervalFromScaled (36894532464908719/31250000000000000:ℚ) (12740629421911,12745102165936), powerIntervalFromScaled (48697810488009137/40000000000000000:ℚ) (13324362409184,13329905416575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18689642521/10964254720:ℚ) (31814087829704,31984214878158), powerIntervalFromScaled (234084284439/137053184000:ℚ) (31951289361579,32122787121640)⟩,⟨powerIntervalFromScaled (21999325149290297/15625000000000000:ℚ) (16472123013254,16484040748438), powerIntervalFromScaled (57902167032993137/40000000000000000:ℚ) (17152227436352,17165643635320)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (199/256:ℚ) (5774795138511,5789358599301)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30180906762589,30334932404267), powerIntervalFromScaled (342672542951/205579776000:ℚ) (30305444204731,30460683440556)⟩,⟨powerIntervalFromScaled (1237540496374325531/1000000000000000000:ℚ) (13646392822053,13652542265132), powerIntervalFromScaled (1274273271111859491/1000000000000000000:ℚ) (14241251552166,14248550039603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394), powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29804748004577,29955122608582)⟩,⟨powerIntervalFromScaled (1186709898876225531/1000000000000000000:ℚ) (12836528119503,12841174072841), powerIntervalFromScaled (1223717187914459491/1000000000000000000:ℚ) (13424611606116,13430342200377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234084284439/137053184000:ℚ) (31951289361579,32122787121640), powerIntervalFromScaled (469096074731/274106368000:ℚ) (32088809285913,32261683690183)⟩,⟨powerIntervalFromScaled (1414578756273325531/1000000000000000000:ℚ) (16585254732523,16597418945869), powerIntervalFromScaled (1454373296074559491/1000000000000000000:ℚ) (17270219625983,17283899826703)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5774795138511,5789358599301), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (30305444204731,30460683440556), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30430258193963,30586716108186)⟩,⟨powerIntervalFromScaled (1242854177948992673/1000000000000000000:ℚ) (13731949074840,13738261500185), powerIntervalFromScaled (1279763737843853041/1000000000000000000:ℚ) (14330848685633,14338323405182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29804748004577,29955122608582), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285)⟩,⟨powerIntervalFromScaled (1192784557933592673/1000000000000000000:ℚ) (12932491307172,12937311627465), powerIntervalFromScaled (1229979096153753041/1000000000000000000:ℚ) (13524936090819,13530855500957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (469096074731/274106368000:ℚ) (32088809285913,32261683690183), powerIntervalFromScaled (58752947573/34263296000:ℚ) (32226647709852,32400904699352)⟩,⟨powerIntervalFromScaled (1421190686067192673/1000000000000000000:ℚ) (16698457962481,16710869931603), powerIntervalFromScaled (1461182596960453041/1000000000000000000:ℚ) (17388295410674,17402240972269)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (201/256:ℚ) (5902068977528,5916361739633)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30430258193963,30586716108186), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30555348819344,30713030503192)⟩,⟨powerIntervalFromScaled (1248153622379626223/1000000000000000000:ℚ) (13817443376305,13823919439018), powerIntervalFromScaled (1285240075544872461/1000000000000000000:ℚ) (14420391072021,14428042728625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285), powerIntervalFromScaled (273154469539/164463820800:ℚ) (30069992536065,30222939352139)⟩,⟨powerIntervalFromScaled (1198848991388626223/1000000000000000000:ℚ) (13028516840513,13033512675847), powerIntervalFromScaled (1236230960439572461/1000000000000000000:ℚ) (13625333661320,13631443106541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58752947573/34263296000:ℚ) (32226647709852,32400904699352), powerIntervalFromScaled (470951086437/274106368000:ℚ) (32364804740365,32540450264520)⟩,⟨powerIntervalFromScaled (1427792573968526223/1000000000000000000:ℚ) (16811730562476,16824391554795), powerIntervalFromScaled (1467982051677672461/1000000000000000000:ℚ) (17506452589943,17520664861091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5902068977528,5916361739633), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30555348819344,30713030503192), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30680716169792,30839626721456)⟩,⟨powerIntervalFromScaled (1253438803037486591/1000000000000000000:ℚ) (13902873566414,13909513910981), powerIntervalFromScaled (161337781952343121/125000000000000000:ℚ) (14509876479471,14517705767107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273154469539/164463820800:ℚ) (30069992536065,30222939352139), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583)⟩,⟨powerIntervalFromScaled (1204903174709586591/1000000000000000000:ℚ) (13124602586515,13129775075433), powerIntervalFromScaled (155309094303930621/125000000000000000:ℚ) (13725802126986,13732102816705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (470951086437/274106368000:ℚ) (32364804740365,32540450264520), powerIntervalFromScaled (47187859229/27410636800:ℚ) (32503280484245,32680320500875)⟩,⟨powerIntervalFromScaled (1434384395139586591/1000000000000000000:ℚ) (16925070402010,16937981674767), powerIntervalFromScaled (184346454195080621/125000000000000000:ℚ) (17624688973433,17639169292378)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (203/256:ℚ) (6030845993570,6044852074177)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30680716169792,30839626721456), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30806360334088,30966504858714)⟩,⟨powerIntervalFromScaled (1258709693426333887/1000000000000000000:ℚ) (13988237496219,13995042756538), powerIntervalFromScaled (51846009984430803/40000000000000000:ℚ) (14599302687200,14607310288906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30336504596886,30492046881855)⟩,⟨powerIntervalFromScaled (1210947083492833887/1000000000000000000:ℚ) (13220746423443,13226096694959), powerIntervalFromScaled (49948178076994803/40000000000000000:ℚ) (13826339308385,13832832442242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47187859229/27410636800:ℚ) (32503280484245,32680320500875), powerIntervalFromScaled (472806098143/274106368000:ℚ) (32642075048111,32820515523421)⟩,⟨powerIntervalFromScaled (1440966124871633887/1000000000000000000:ℚ) (17038475360648,17051638160920), powerIntervalFromScaled (59262052643258803/40000000000000000:ℚ) (17743002380810,17757752075372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6030845993570,6044852074177), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30806360334088,30966504858714), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30932281400872,31093665010553)⟩,⟨powerIntervalFromScaled (252793253436249831/200000000000000000:ℚ) (14073533027766,14080503827174), powerIntervalFromScaled (130158402920640467/100000000000000000:ℚ) (14688667485403,14696854073302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30336504596886,30492046881855), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999)⟩,⟨powerIntervalFromScaled (243396138692209831/200000000000000000:ℚ) (13316946240705,13322475414320), powerIntervalFromScaled (125492602685100467/100000000000000000:ℚ) (13926943037184,13933629805057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (472806098143/274106368000:ℚ) (32642075048111,32820515523421), powerIntervalFromScaled (6966670647/4030976000:ℚ) (32781188538409,32961035446974)⟩,⟨powerIntervalFromScaled (289507547716709831/200000000000000000:ℚ) (17151943327918,17165358892627), powerIntervalFromScaled (148832107284850467/100000000000000000:ℚ) (17861390641661,17876411029253)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (205/256:ℚ) (6161128868013,6174832108293)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30932281400872,31093665010553), powerIntervalFromScaled (346570454573/205579776000:ℚ) (31058479458649,31221107272412)⟩,⟨powerIntervalFromScaled (1269208498067106683/1000000000000000000:ℚ) (14158758034006,14165894985300), powerIntervalFromScaled (1307003566229445943/1000000000000000000:ℚ) (14777968675164,14786334910489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30604285063566,30762446142862)⟩,⟨powerIntervalFromScaled (1223003980462506683/1000000000000000000:ℚ) (13413199938744,13418909124455), powerIntervalFromScaled (1261137453274445943/1000000000000000000:ℚ) (14027611156017,14034492738029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6966670647/4030976000:ℚ) (32781188538409,32961035446974), powerIntervalFromScaled (474661109849/274106368000:ℚ) (32920621061411,33101880386167)⟩,⟨powerIntervalFromScaled (1454099211820806683/1000000000000000000:ℚ) (17265472203216,17279141759150), powerIntervalFromScaled (1495080877604945943/1000000000000000000:ℚ) (17979851595404,17995143983043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6161128868013,6174832108293), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (31058479458649,31221107272412), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31184954595783,31348831739585)⟩,⟨powerIntervalFromScaled (637218179988854003/500000000000000000:ℚ) (14243910398701,14251214104168), powerIntervalFromScaled (1312408832641542003/1000000000000000000:ℚ) (14867204068375,14875750601490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30604285063566,30762446142862), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095)⟩,⟨powerIntervalFromScaled (614508460234704003/500000000000000000:ℚ) (13509505428908,13515395727228), powerIntervalFromScaled (1267338705392542003/1000000000000000000:ℚ) (14128341518376,14135419084913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (474661109849/274106368000:ℚ) (32920621061411,33101880386167), powerIntervalFromScaled (237794307851/137053184000:ℚ) (33060372723217,33243050455449)⟩,⟨powerIntervalFromScaled (730325260126954003/500000000000000000:ℚ) (17379059895711,17392984659533), powerIntervalFromScaled (1501830704227942003/1000000000000000000:ℚ) (18098383091198,18113948775519)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (207/256:ℚ) (6292920260657,6306304326936)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31184954595783,31348831739585), powerIntervalFromScaled (115956586149/68526592000:ℚ) (31311706900501,31476838507219)⟩,⟨powerIntervalFromScaled (159956228366756777/125000000000000000:ℚ) (14328988016338,14336459067777), powerIntervalFromScaled (263559960108014961/200000000000000000:ℚ) (14956371487637,14965098958064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30873334809683,31034138077154)⟩,⟨powerIntervalFromScaled (154377436197106777/125000000000000000:ℚ) (13605860633338,13611933135308), powerIntervalFromScaled (254705951506714961/200000000000000000:ℚ) (14229131988488,14236406700210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (237794307851/137053184000:ℚ) (33060372723217,33243050455449), powerIntervalFromScaled (95303224311/54821273600:ℚ) (33200443629755,33384545769085)⟩,⟨powerIntervalFromScaled (183398954959681777/125000000000000000:ℚ) (17492704324250,17506885502517), powerIntervalFromScaled (301714105345334961/200000000000000000:ℚ) (18216982987844,18232823255108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6292920260657,6306304326936), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (31311706900501,31476838507219), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31438736460894,31605127670313)⟩,⟨powerIntervalFromScaled (256969774616655993/200000000000000000:ℚ) (14413988792035,14421627770783), powerIntervalFromScaled (1323176442157270767/1000000000000000000:ℚ) (15045468766184,15054377802625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30873334809683,31034138077154), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301)⟩,⟨powerIntervalFromScaled (248202332800295993/200000000000000000:ℚ) (13702263484854,13708519272055), powerIntervalFromScaled (1279710584156070767/1000000000000000000:ℚ) (14329980441213,14337453449068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95303224311/54821273600:ℚ) (33200443629755,33384545769085), powerIntervalFromScaled (29840226713/17131648000:ℚ) (33340833886780,33526366441158)⟩,⟨powerIntervalFromScaled (294744509201735993/200000000000000000:ℚ) (17606403417270,17620842206441), powerIntervalFromScaled (1515300319241770767/1000000000000000000:ℚ) (18335649153703,18351765279816)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (209/256:ℚ) (6426222810106,6439271195021)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31438736460894,31605127670313), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31566043364918,31733699323725)⟩,⟨powerIntervalFromScaled (1290033472698076851/1000000000000000000:ℚ) (14498910641472,14506718118431), powerIntervalFromScaled (265707745971841847/200000000000000000:ℚ) (15134493747796,15143584968161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31143654705888,31307123623606)⟩,⟨powerIntervalFromScaled (1246993420080876851/1000000000000000000:ℚ) (13798711926849,13805152071419), powerIntervalFromScaled (257176231969461847/200000000000000000:ℚ) (14430884761933,14438557207168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29840226713/17131648000:ℚ) (33340833886780,33526366441158), powerIntervalFromScaled (478371133261/274106368000:ℚ) (33481543599880,33668512585570)⟩,⟨powerIntervalFromScaled (1480243215286676851/1000000000000000000:ℚ) (17720155112709,17734852699166), powerIntervalFromScaled (304404011208741847/200000000000000000:ℚ) (18454379466604,18470772717127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6426222810106,6439271195021), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31566043364918,31733699323725), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31693627700389,31862553562163)⟩,⟨powerIntervalFromScaled (1295203600174650807/1000000000000000000:ℚ) (14583751490789,14591728026451), powerIntervalFromScaled (666943318071728243/500000000000000000:ℚ) (15223444286705,15232718298133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31143654705888,31307123623606), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945)⟩,⟨powerIntervalFromScaled (1252964734271650807/1000000000000000000:ℚ) (13895203913168,13901829477815), powerIntervalFromScaled (646020729660828243/500000000000000000:ℚ) (14531842846431,14539715860607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (478371133261/274106368000:ℚ) (33481543599880,33668512585570), powerIntervalFromScaled (239649319557/137053184000:ℚ) (33622572874469,33810984316039)⟩,⟨powerIntervalFromScaled (1486753623670850807/1000000000000000000:ℚ) (17833957357914,17848914917973), powerIntervalFromScaled (764364855765528243/500000000000000000:ℚ) (18573171813748,18589843443911)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31693627700389,31862553562163), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31949629016273,32121110172243)⟩,⟨powerIntervalFromScaled (1292714151450580573/1000000000000000000:ℚ) (14542880660346,14550775664745), powerIntervalFromScaled (1352162102844301883/1000000000000000000:ℚ) (15528649782869,15538556694408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271)⟩,⟨powerIntervalFromScaled (1251280504567480573/1000000000000000000:ℚ) (13867966611622,13874539737921), powerIntervalFromScaled (1311954036847101883/1000000000000000000:ℚ) (14859689350111,14868220669878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239649319557/137053184000:ℚ) (33622572874469,33810984316039), powerIntervalFromScaled (24057682541/13705318400:ℚ) (33905590528931,34096904989128)⟩,⟨powerIntervalFromScaled (1485608668858580573/1000000000000000000:ℚ) (17813926895986,17828838621119), powerIntervalFromScaled (1549741584532801883/1000000000000000000:ℚ) (18946726623739,18964280806846)⟩⟩])

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31949629016273,32121110172243), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32206741108391,32380798255358)⟩,⟨powerIntervalFromScaled (260579433071925191/200000000000000000:ℚ) (14710289245104,14718519257403), powerIntervalFromScaled (1362842345708234173/1000000000000000000:ℚ) (15707892548898,15718175224836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462)⟩,⟨powerIntervalFromScaled (252617212326885191/200000000000000000:ℚ) (14059239053357,14066182058958), powerIntervalFromScaled (1324287837818634173/1000000000000000000:ℚ) (15063906643972,15072853349692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24057682541/13705318400:ℚ) (33905590528931,34096904989128), powerIntervalFromScaled (241504331263/137053184000:ℚ) (34189887690112,34384129366581)⟩,⟨powerIntervalFromScaled (299698663325085191/200000000000000000:ℚ) (18039745708779,18055176052182), powerIntervalFromScaled (1563175456830534173/1000000000000000000:ℚ) (19186780099571,19204907088130)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32206741108391,32380798255358), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32464964674442,32641618564026)⟩,⟨powerIntervalFromScaled (1313021751121788219/1000000000000000000:ℚ) (14877333381887,14885900430256), powerIntervalFromScaled (1373464665788168387/1000000000000000000:ℚ) (15886803493200,15897464199988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664)⟩,⟨powerIntervalFromScaled (1274849344337088219/1000000000000000000:ℚ) (14250644002911,14257960926412), powerIntervalFromScaled (1336580180851968387/1000000000000000000:ℚ) (15268307444383,15277673935041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241504331263/137053184000:ℚ) (34189887690112,34384129366581), powerIntervalFromScaled (60607959279/34263296000:ℚ) (34475465195274,34672658351694)⟩,⟨powerIntervalFromScaled (1511336409293888219/1000000000000000000:ℚ) (18265724357208,18281677796270), powerIntervalFromScaled (1576568644554968387/1000000000000000000:ℚ) (19427050485068,19445755165480)⟩⟩])

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32464964674442,32641618564026), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32724300409993,32903571848495)⟩,⟨powerIntervalFromScaled (1323087710234252663/1000000000000000000:ℚ) (15043997023778,15052903054807), powerIntervalFromScaled (1384028848599080667/1000000000000000000:ℚ) (16065365882299,16076406800970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007)⟩,⟨powerIntervalFromScaled (1286570170460752663/1000000000000000000:ℚ) (14442165617226,14449860422871), powerIntervalFromScaled (1348830868950280667/1000000000000000000:ℚ) (15472875356763,15482665954126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60607959279/34263296000:ℚ) (34475465195274,34672658351694), powerIntervalFromScaled (243359342969/137053184000:ℚ) (34762323879014,34962492844922)⟩,⟨powerIntervalFromScaled (1524137762317452663/1000000000000000000:ℚ) (18491846901173,18508327833825), powerIntervalFromScaled (1589920948241780667/1000000000000000000:ℚ) (19667521269383,19686808445688)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32724300409993,32903571848495), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32984749008493,33166658856756)⟩,⟨powerIntervalFromScaled (53323793841381123/40000000000000000:ℚ) (15210264282115,15219511161237), powerIntervalFromScaled (1394534681640294017/1000000000000000000:ℚ) (16243563140695,16254986367261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624)⟩,⟨powerIntervalFromScaled (51929934382445123/40000000000000000:ℚ) (14633788208638,14641864786556), powerIntervalFromScaled (1361039707027094017/1000000000000000000:ℚ) (15677594140851,15687813089694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243359342969/137053184000:ℚ) (34762323879014,34962492844922), powerIntervalFromScaled (122143424411/68526592000:ℚ) (35050464573285,35253633743899)⟩,⟨powerIntervalFromScaled (61475887717465123/40000000000000000:ℚ) (18718097541391,18735110286353), powerIntervalFromScaled (1603232170354594017/1000000000000000000:ℚ) (19908176081936,19928050476037)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32984749008493,33166658856756), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33246311161288,33430880334556)⟩,⟨powerIntervalFromScaled (67152148183417717/50000000000000000:ℚ) (15376119424192,15385708936101), powerIntervalFromScaled (702490977180064189/500000000000000000:ℚ) (16421378848588,16433186394448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678)⟩,⟨powerIntervalFromScaled (65494186646647717/50000000000000000:ℚ) (14825496241897,14833958408345), powerIntervalFromScaled (686603250936164189/500000000000000000:ℚ) (15882447707801,15893099176124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122143424411/68526592000:ℚ) (35050464573285,35253633743899), powerIntervalFromScaled (9808574187/5482127360:ℚ) (35339888107410,35546081943461)⟩,⟨powerIntervalFromScaled (77480726007377717/50000000000000000:ℚ) (18944460616980,18962009413999), powerIntervalFromScaled (808251057625314189/500000000000000000:ℚ) (20148998690039,20169464941916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33246311161288,33430880334556), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33508987557637,33696237025419)⟩,⟨powerIntervalFromScaled (1352931870057033433/1000000000000000000:ℚ) (15541546870995,15551480720077), powerIntervalFromScaled (1415370458121576241/1000000000000000000:ℚ) (16598796739678,16610990532023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378)⟩,⟨powerIntervalFromScaled (1321476113578033433/1000000000000000000:ℚ) (15017274331260,15026125828870), powerIntervalFromScaled (1385331062117476241/1000000000000000000:ℚ) (16087420117338,16098508196595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9808574187/5482127360:ℚ) (35339888107410,35546081943461), powerIntervalFromScaled (15383866283/8565824000:ℚ) (35630595308104,35839838335659)⟩,⟨powerIntervalFromScaled (1562289564669233433/1000000000000000000:ℚ) (19170920603071,19189009613173), powerIntervalFromScaled (1629730589145576241/1000000000000000000:ℚ) (20389972996556,20411035664494)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33508987557637,33696237025419), powerIntervalFromScaled (1440852581/822319104:ℚ) (33772778884720,33962729670656)⟩,⟨powerIntervalFromScaled (340690343466666179/250000000000000000:ℚ) (15706531195038,15716811005797), powerIntervalFromScaled (22276562283878617/15625000000000000:ℚ) (16775800699021,16788382581244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004)⟩,⟨powerIntervalFromScaled (333256331543566179/250000000000000000:ℚ) (15209107237693,15218351735719), powerIntervalFromScaled (21834581221922367/15625000000000000:ℚ) (16292495575039,16304024280363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/8565824000:ℚ) (35630595308104,35839838335659), powerIntervalFromScaled (247069366381/137053184000:ℚ) (35922586999489,36134903809784)⟩,⟨powerIntervalFromScaled (393730537228341179/250000000000000000:ℚ) (19397462108535,19416095414264), powerIntervalFromScaled (25670584376266117/15625000000000000:ℚ) (20631083037669,20652746598480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33772778884720,33962729670656), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34037685827657,34230359009379)⟩,⟨powerIntervalFromScaled (686265642738459271/500000000000000000:ℚ) (15871057118242,15881684435732), powerIntervalFromScaled (71798516679547827/50000000000000000:ℚ) (16952374760955,16965346493063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923)⟩,⟨powerIntervalFromScaled (672265598523109271/500000000000000000:ℚ) (15400979866178,15410620960747), powerIntervalFromScaled (70472636117267827/50000000000000000:ℚ) (16497658429678,16509631700111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247069366381/137053184000:ℚ) (35922586999489,36134903809784), powerIntervalFromScaled (123998436117/68526592000:ℚ) (36215864003115,36431279252381)⟩,⟨powerIntervalFromScaled (793756048476909271/500000000000000000:ℚ) (19624069873750,19643251479421), powerIntervalFromScaled (82803117894557827/50000000000000000:ℚ) (20872312980683,20894581829935)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34037685827657,34230359009379), powerIntervalFromScaled (181405876499/102789888000:ℚ) (34303709069521,34499125778519)⟩,⟨powerIntervalFromScaled (691120708476300697/500000000000000000:ℚ) (16035109509917,16046085800170), powerIntervalFromScaled (723090648648433289/500000000000000000:ℚ) (17128503107105,17141866366134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614)⟩,⟨powerIntervalFromScaled (677996777068300697/500000000000000000:ℚ) (15592877263112,15602918477476), powerIntervalFromScaled (710724724253183289/500000000000000000:ℚ) (16702893170695,16715314869420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123998436117/68526592000:ℚ) (36215864003115,36431279252381), powerIntervalFromScaled (248924378087/137053184000:ℚ) (36510427137976,36728965547272)⟩,⟨powerIntervalFromScaled (800029617249200697/500000000000000000:ℚ) (19850728768470,19870462600417), powerIntervalFromScaled (834582637086083289/500000000000000000:ℚ) (21113647121933,21136525574177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (34303709069521,34499125778519), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34570849291348,34769030712838)⟩,⟨powerIntervalFromScaled (173986447751714859/125000000000000000:ℚ) (16198673384762,16210000035226), powerIntervalFromScaled (1456332675977375457/1000000000000000000:ℚ) (17304170064433,17317926444862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687)⟩,⟨powerIntervalFromScaled (170926528372102359/125000000000000000:ℚ) (15784784613769,15795229398555), powerIntervalFromScaled (1433403192362275457/1000000000000000000:ℚ) (16908184425717,16921058340294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248924378087/137053184000:ℚ) (36510427137976,36728965547272), powerIntervalFromScaled (12492594197/6852659200:ℚ) (36806277220527,37027963575572)⟩,⟨powerIntervalFromScaled (201570423607402359/125000000000000000:ℚ) (20077423789717,20097713696545), powerIntervalFromScaled (1682225962250775457/1000000000000000000:ℚ) (21355069884721,21378562173723)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34570849291348,34769030712838), powerIntervalFromScaled (60901726791/34263296000:ℚ) (34839107172154,35040074544943)⟩,⟨powerIntervalFromScaled (1401481596007832367/1000000000000000000:ℚ) (16361733900962,16373412220934), powerIntervalFromScaled (45825758439931089/31250000000000000:ℚ) (17479360103345,17493511117520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34630172871479,34828969556901)⟩,⟨powerIntervalFromScaled (1378787046660232367/1000000000000000000:ℚ) (15976687239871,15987538973340), powerIntervalFromScaled (45166055352299839/31250000000000000:ℚ) (17113516958170,17126846800768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12492594197/6852659200:ℚ) (36806277220527,37027963575572), powerIntervalFromScaled (250779389793/137053184000:ℚ) (37103415064703,37328274215707)⟩,⟨powerIntervalFromScaled (1625024388925732367/1000000000000000000:ℚ) (20304140059776,20324989812612), powerIntervalFromScaled (52976382411068589/31250000000000000:ℚ) (21596565817324,21620676096297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (34839107172154,35040074544943), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35108483388948,35312258005301)⟩,⟨powerIntervalFromScaled (1411011275882439121/1000000000000000000:ℚ) (16524276358322,16536307579387), powerIntervalFromScaled (147645588176816107/100000000000000000:ℚ) (17654057835881,17668604914429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34630172871479,34828969556901), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187)⟩,⟨powerIntervalFromScaled (1390117845814939121/1000000000000000000:ℚ) (16168570597226,16179832585529), powerIntervalFromScaled (145718100425676107/100000000000000000:ℚ) (17318875664979,17332665072617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250779389793/137053184000:ℚ) (37103415064703,37328274215707), powerIntervalFromScaled (125853447823/68526592000:ℚ) (37401841481934,37629898343436)⟩,⟨powerIntervalFromScaled (1637442065137339121/1000000000000000000:ℚ) (20530862824221,20552276116971), powerIntervalFromScaled (170821991558166107/100000000000000000:ℚ) (21838119591084,21862851932923)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35108483388948,35312258005301), powerIntervalFromScaled (10823793191/6046464000:ℚ) (35378978616741,35585581822252)⟩,⟨powerIntervalFromScaled (1420480440158531053/1000000000000000000:ℚ) (16686286196475,16698671472946), powerIntervalFromScaled (46450853591051137/31250000000000000:ℚ) (17828248013920,17843192506179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35206556733382,35411355792665)⟩,⟨powerIntervalFromScaled (1401404458577631053/1000000000000000000:ℚ) (16360420273447,16372095750882), powerIntervalFromScaled (22953198624295881/15625000000000000:ℚ) (17524245574320,17538498109108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125853447823/68526592000:ℚ) (37401841481934,37629898343436), powerIntervalFromScaled (14860847147/8061952000:ℚ) (37701557281163,37932836831863)⟩,⟨powerIntervalFromScaled (1649816249457131053/1000000000000000000:ℚ) (20757577450017,20779557899620), powerIntervalFromScaled (6723253187010689/3906250000000000:ℚ) (22079715998511,22105074396027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (35378978616741,35585581822252), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35650593528564,35860046722022)⟩,⟨powerIntervalFromScaled (285977781780750717/200000000000000000:ℚ) (16847748993121,16860489402479), powerIntervalFromScaled (9352114844042671/6250000000000000:ℚ) (18001915527476,18017258701916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35206556733382,35411355792665), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666)⟩,⟨powerIntervalFromScaled (282529344113570717/200000000000000000:ℚ) (16552221985737,16564314115010), powerIntervalFromScaled (9254904478820171/6250000000000000:ℚ) (17729611843469,17744330992846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14860847147/8061952000:ℚ) (37701557281163,37932836831863), powerIntervalFromScaled (31695238419/17131648000:ℚ) (38002563268863,38237090551459)⟩,⟨powerIntervalFromScaled (332429355069190717/200000000000000000:ℚ) (20984269423665,21006820570347), powerIntervalFromScaled (2709441809360199/1562500000000000:ℚ) (22321339951480,22347328317640)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35650593528564,35860046722022), powerIntervalFromScaled (92976720029/51394944000:ℚ) (36197185086589,36412402664443)⟩,⟨powerIntervalFromScaled (710624760482743219/500000000000000000:ℚ) (16699466364652,16711880545776), powerIntervalFromScaled (1533863792910464937/1000000000000000000:ℚ) (18664230826934,18681116593655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715)⟩,⟨powerIntervalFromScaled (702928743060643219/500000000000000000:ℚ) (16436308286850,16448148227893), powerIntervalFromScaled (1522098099937664937/1000000000000000000:ℚ) (18455759830956,18472156309880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31695238419/17131648000:ℚ) (38002563268863,38237090551459), powerIntervalFromScaled (127708459529/68526592000:ℚ) (38608449023314,38849547152975)⟩,⟨powerIntervalFromScaled (828223247497693219/500000000000000000:ℚ) (20879375731445,20901662363642), powerIntervalFromScaled (1777578241763664937/1000000000000000000:ℚ) (23143501092020,23171661242776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (36197185086589,36412402664443), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36748263408105,36969331600632)⟩,⟨powerIntervalFromScaled (1439414484428229311/1000000000000000000:ℚ) (17011718732493,17024822088585), powerIntervalFromScaled (1553611042286650761/1000000000000000000:ℚ) (19015773520159,19033492009868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888)⟩,⟨powerIntervalFromScaled (1427771898945729311/1000000000000000000:ℚ) (16811375452819,16824035662714), powerIntervalFromScaled (1545700193512250761/1000000000000000000:ℚ) (18874696121605,18892079287773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127708459529/68526592000:ℚ) (38608449023314,38849547152975), powerIntervalFromScaled (64317982691/34263296000:ℚ) (39219505148287,39467275059731)⟩,⟨powerIntervalFromScaled (1680540878100729311/1000000000000000000:ℚ) (21323873154439,21347285899204), powerIntervalFromScaled (1803405388196550761/1000000000000000000:ℚ) (23635640875885,23665121445640)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36748263408105,36969331600632), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37303833807285,37530839265699)⟩,⟨powerIntervalFromScaled (91083305736335261/62500000000000000:ℚ) (17321509019349,17335304343136), powerIntervalFromScaled (1573114040545357823/1000000000000000000:ℚ) (19364985811263,19383540851388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301)⟩,⟨powerIntervalFromScaled (90594086308772761/62500000000000000:ℚ) (17185963426805,17199454988410), powerIntervalFromScaled (1569125046005557823/1000000000000000000:ℚ) (19293398133655,19311780932089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64317982691/34263296000:ℚ) (39219505148287,39467275059731), powerIntervalFromScaled (25912694247/13705318400:ℚ) (39835738008303,40090281142433)⟩,⟨powerIntervalFromScaled (106528566612472761/62500000000000000:ℚ) (21767983847391,21792535169875), powerIntervalFromScaled (1829058228218757823/1000000000000000000:ℚ) (24127670316810,24158485895543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37303833807285,37530839265699), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (737501690364137231/500000000000000000:ℚ) (17628729122594,17643218621158), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (735528345740037231/500000000000000000:ℚ) (17559964539827,17574297982033), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25912694247/13705318400:ℚ) (39835738008303,40090281142433), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40457153929904,40718572231283)⟩,⟨powerIntervalFromScaled (864096900415037231/500000000000000000:ℚ) (22211597865946,22237299635989), powerIntervalFromScaled (370907077344708001/200000000000000000:ℚ) (24619473423162,24651637967948)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T6Pack4Fast.wy smallRowParametersB7T6Pack4Fast.wz smallRowParametersB7T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5324921273129/8000000000000:ℚ),(5073809273129/8000000000000:ℚ),(48681/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (371798021/2141456000:ℚ) (219949744546,223834735446)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527391294123858421/1000000000000000000:ℚ) (3927205502527,3932520632067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/2141456000:ℚ) (219949744546,223834735446), powerIntervalFromScaled (3714001811/12848736000:ℚ) (668251769742,676597362550)⟩,⟨powerIntervalFromScaled (28498785420772453/62500000000000000:ℚ) (3175256004883,3180531478502), powerIntervalFromScaled (700925165077155381/1000000000000000000:ℚ) (5950488202365,5954959781212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769), powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614)⟩,⟨powerIntervalFromScaled (27279968732872453/62500000000000000:ℚ) (2978849587830,2984074448809), powerIntervalFromScaled (687311206005955381/1000000000000000000:ℚ) (5782410507201,5786995716272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785), powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124)⟩,⟨powerIntervalFromScaled (26468328860934953/62500000000000000:ℚ) (2850272407165,2855454053979), powerIntervalFromScaled (681979575288555381/1000000000000000000:ℚ) (5717001575833,5721629106557)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/12848736000:ℚ) (668251769742,676597362550), powerIntervalFromScaled (2970405769/8565824000:ℚ) (993806103571,1004387255434)⟩,⟨powerIntervalFromScaled (620574503189118643/1000000000000000000:ℚ) (4980893538952,4985919605361), powerIntervalFromScaled (46197533994914623/62500000000000000:ℚ) (6430573895994,6434683731000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1206096099745,1217855487909)⟩,⟨powerIntervalFromScaled (599227679941618643/1000000000000000000:ℚ) (4732598251281,4737724325160), powerIntervalFromScaled (44987467837877123/62500000000000000:ℚ) (6186006819410,6190307665679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155)⟩,⟨powerIntervalFromScaled (581082641617018643/1000000000000000000:ℚ) (4524720676252,4529916021762), powerIntervalFromScaled (44180940628545873/62500000000000000:ℚ) (6024669870974,6029089103390)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/8565824000:ℚ) (993806103571,1004387255434), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (165962383175530219/250000000000000000:ℚ) (5496346487627,5501108731860), powerIntervalFromScaled (31178222166853299/40000000000000000:ℚ) (6949052959705,6952713973908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1206096099745,1217855487909), powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294)⟩,⟨powerIntervalFromScaled (160352602187330219/250000000000000000:ℚ) (5227073242358,5231982468888), powerIntervalFromScaled (30329062182157299/40000000000000000:ℚ) (6674316845145,6678222927989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (154291656065130219/250000000000000000:ℚ) (4940986766672,4946030137992), powerIntervalFromScaled (29606719963301299/40000000000000000:ℚ) (6443381637311,6447481094108)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (7424025223/17131648000:ℚ) (1615518165792,1629083867136)⟩,⟨powerIntervalFromScaled (357098431252520029/500000000000000000:ℚ) (6115795181893,6120148305446), powerIntervalFromScaled (772481047417737229/1000000000000000000:ℚ) (6858406776641,6862150415536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294), powerIntervalFromScaled (927505853/2015488000:ℚ) (1841626026272,1855974818305)⟩,⟨powerIntervalFromScaled (345753883694070029/500000000000000000:ℚ) (5834059100435,5838610134619), powerIntervalFromScaled (750133805740337229/1000000000000000000:ℚ) (6570508566221,6574503026863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833)⟩,⟨powerIntervalFromScaled (331927639717670029/500000000000000000:ℚ) (5496415994201,5501178197989), powerIntervalFromScaled (725973331651937229/1000000000000000000:ℚ) (6263669135267,6267910815024)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (7424025223/17131648000:ℚ) (1615518165792,1629083867136), powerIntervalFromScaled (698684981/1511616000:ℚ) (1859306733537,1873711157141)⟩,⟨powerIntervalFromScaled (722481552691051899/1000000000000000000:ℚ) (6219707643171,6223982986814), powerIntervalFromScaled (3047399805588967/3906250000000000:ℚ) (6957895157569,6961548020169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1841626026272,1855974818305), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082)⟩,⟨powerIntervalFromScaled (699746280696951899/1000000000000000000:ℚ) (5935873724618,5940355459041), powerIntervalFromScaled (2959076422588967/3906250000000000:ℚ) (6665279020076,6669192890625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833), powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907)⟩,⟨powerIntervalFromScaled (668442168714451899/1000000000000000000:ℚ) (5551982613887,5556712079376), powerIntervalFromScaled (22810918390408611/31250000000000000:ℚ) (6313846451513,6318049162526)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (698684981/1511616000:ℚ) (1859306733537,1873711157141), powerIntervalFromScaled (25238503039/51394944000:ℚ) (2121740005681,2136882946591)⟩,⟨powerIntervalFromScaled (726453845038836277/1000000000000000000:ℚ) (6269726439434,6273963445718), powerIntervalFromScaled (783503654590925311/1000000000000000000:ℚ) (7001837163996,7005449275999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028)⟩,⟨powerIntervalFromScaled (703880488895136277/1000000000000000000:ℚ) (5987174758260,5991620615279), powerIntervalFromScaled (760833102019225311/1000000000000000000:ℚ) (6707860984201,6711738008244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079)⟩,⟨powerIntervalFromScaled (668679459290036277/1000000000000000000:ℚ) (5554861999269,5559589746317), powerIntervalFromScaled (729599796393125311/1000000000000000000:ℚ) (6309429582976,6313635747431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (25238503039/51394944000:ℚ) (2121740005681,2136882946591), powerIntervalFromScaled (2226809727/4282912000:ℚ) (2403022458149,2418791256636)⟩,⟨powerIntervalFromScaled (181530804148781503/250000000000000000:ℚ) (6265558371806,6269798594844), powerIntervalFromScaled (391299903333114671/500000000000000000:ℚ) (6990040739394,6993663830326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028), powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321)⟩,⟨powerIntervalFromScaled (175980965706656503/250000000000000000:ℚ) (5987713719448,5992159196161), powerIntervalFromScaled (380038915098464671/500000000000000000:ℚ) (6698135794101,6702021267953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079), powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657)⟩,⟨powerIntervalFromScaled (166144589023256503/250000000000000000:ℚ) (5505163797545,5509920901045), powerIntervalFromScaled (362468713515314671/500000000000000000:ℚ) (6250616909064,6254868630383)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/4282912000:ℚ) (2403022458149,2418791256636), powerIntervalFromScaled (28204930409/51394944000:ℚ) (2703348929357,2719618950174)⟩,⟨powerIntervalFromScaled (352295809042881/488281250000000:ℚ) (6207390330996,6211675026284), powerIntervalFromScaled (194359210916217929/250000000000000000:ℚ) (6922777611903,6926462753222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962)⟩,⟨powerIntervalFromScaled (5467908445632971/7812500000000000:ℚ) (5937683056934,5942163536874), powerIntervalFromScaled (188819007679417929/250000000000000000:ℚ) (6636410087477,6640348714973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815)⟩,⟨powerIntervalFromScaled (20504767773616259/31250000000000000:ℚ) (5403501340010,5408316467328), powerIntervalFromScaled (178994534101317929/250000000000000000:ℚ) (6138090548739,6142427197552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (28204930409/51394944000:ℚ) (2703348929357,2719618950174), powerIntervalFromScaled (14844072047/25697472000:ℚ) (3022905574356,3039540643275)⟩,⟨powerIntervalFromScaled (356302316761020643/500000000000000000:ℚ) (6095887677971,6100255412489), powerIntervalFromScaled (768032214903579289/1000000000000000000:ℚ) (6800782736477,6804578001029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453)⟩,⟨powerIntervalFromScaled (345902113952120643/500000000000000000:ℚ) (5837713222456,5842261813663), powerIntervalFromScaled (746449119346679289/1000000000000000000:ℚ) (6523414297658,6527448072608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377)⟩,⟨powerIntervalFromScaled (321709250505920643/500000000000000000:ℚ) (5250996414832,5255893380165), powerIntervalFromScaled (702741016904479289/1000000000000000000:ℚ) (5973021249471,5977477068479)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (14844072047/25697472000:ℚ) (3022905574356,3039540643275), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034)⟩,⟨powerIntervalFromScaled (663589300061078597/1000000000000000000:ℚ) (5493199271886,5497963346079), powerIntervalFromScaled (385241718006135033/500000000000000000:ℚ) (6832513502202,6836280425959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658)⟩,⟨powerIntervalFromScaled (645078077098678597/1000000000000000000:ℚ) (5270793569856,5275680269442), powerIntervalFromScaled (374849166998835033/500000000000000000:ℚ) (6564937200681,6568936337821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377), powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293)⟩,⟨powerIntervalFromScaled (586636968335178597/1000000000000000000:ℚ) (4588040346460,4593216026433), powerIntervalFromScaled (350662538259785033/500000000000000000:ℚ) (5955448427500,5959916547690)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (377824231618212769/500000000000000000:ℚ) (6641191145036,6645125684995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (368567005365162769/500000000000000000:ℚ) (6404835016845,6408965596644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (339328551653212769/500000000000000000:ℚ) (5676360089136,5681013371854)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (336660527465435033/500000000000000000:ℚ) (5611279691885,5615973334296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (293606169823635033/500000000000000000:ℚ) (4594615465972,4599789031123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (426101261988535033/500000000000000000:ℚ) (7916530645290,7919207500893)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (11869687879/8565824000:ℚ) (20296643815652,20362961113627)⟩,⟨powerIntervalFromScaled (99854841522380219/250000000000000000:ℚ) (2616711846693,2621793233629), powerIntervalFromScaled (26390091035645299/40000000000000000:ℚ) (5446860935484,5451651650634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994), powerIntervalFromScaled (927505853/685265920:ℚ) (19286917796992,19345386225791)⟩,⟨powerIntervalFromScaled (78484799524580219/250000000000000000:ℚ) (1840675077172,1845188539615), powerIntervalFromScaled (22319791484301299/40000000000000000:ℚ) (4264516885265,4269779384852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042)⟩,⟨powerIntervalFromScaled (144234464793505219/250000000000000000:ℚ) (4477651146064,4482860280578), powerIntervalFromScaled (33905923977305299/40000000000000000:ℚ) (7854801610904,7857546600333)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (11869687879/8565824000:ℚ) (20296643815652,20362961113627), powerIntervalFromScaled (1090949333/755808000:ℚ) (22175990131469,22257529139858)⟩,⟨powerIntervalFromScaled (495297610297718643/1000000000000000000:ℚ) (3583039478039,3588365020804), powerIntervalFromScaled (48522414679914623/62500000000000000:ℚ) (6908756617422,6912454574441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19286917796992,19345386225791), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631)⟩,⟨powerIntervalFromScaled (394325008431718643/1000000000000000000:ℚ) (2568100840693,2573157651497), powerIntervalFromScaled (41114169659745873/62500000000000000:ℚ) (5423653349696,5428457193442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042)⟩,⟨powerIntervalFromScaled (681684113074818643/1000000000000000000:ℚ) (5713383688313,5718013528454), powerIntervalFromScaled (60833456131064623/62500000000000000:ℚ) (9612878982166,9613428196589)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090949333/755808000:ℚ) (22175990131469,22257529139858), powerIntervalFromScaled (38575491007/25697472000:ℚ) (24145360984839,24243644849520)⟩,⟨powerIntervalFromScaled (58979215555199933/100000000000000000:ℚ) (4624133083655,4629296987324), powerIntervalFromScaled (891904624483755381/1000000000000000000:ℚ) (8461038601679,8463084910077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713)⟩,⟨powerIntervalFromScaled (47222157983939933/100000000000000000:ℚ) (3341816644416,3347121209950), powerIntervalFromScaled (755462020003055381/1000000000000000000:ℚ) (6638797566734,6642734153691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182)⟩,⟨powerIntervalFromScaled (78510842773199933/100000000000000000:ℚ) (7022797053593,7026389587383), powerIntervalFromScaled (1098026465749955381/1000000000000000000:ℚ) (11461528443556,11463794381142)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (38575491007/25697472000:ℚ) (24145360984839,24243644849520), powerIntervalFromScaled (78634195699/51394944000:ℚ) (25163994550484,25271236551375)⟩,⟨powerIntervalFromScaled (368042231773194659/500000000000000000:ℚ) (6391517585855,6395658840446), powerIntervalFromScaled (225296799082203077/250000000000000000:ℚ) (8589985645589,8591875088709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246)⟩,⟨powerIntervalFromScaled (300400272597894659/500000000000000000:ℚ) (4750755969684,4755875356991), powerIntervalFromScaled (188839989353978077/250000000000000000:ℚ) (6637487391541,6641425098437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624)⟩,⟨powerIntervalFromScaled (470195123344144659/500000000000000000:ℚ) (9141294674233,9142482395710), powerIntervalFromScaled (277976280888428077/250000000000000000:ℚ) (11673463193456,11676081043095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (78634195699/51394944000:ℚ) (25163994550484,25271236551375), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575)⟩,⟨powerIntervalFromScaled (49041234877234953/62500000000000000:ℚ) (7016935003179,7020533021714), powerIntervalFromScaled (7644479086768459/8000000000000000:ℚ) (9357507255298,9358406491187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835)⟩,⟨powerIntervalFromScaled (40006121240991203/62500000000000000:ℚ) (5211455931863,5216373077251), powerIntervalFromScaled (6400481284576459/8000000000000000:ℚ) (7219027606785,7222432494822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166)⟩,⟨powerIntervalFromScaled (62092631734247453/62500000000000000:ℚ) (9904927871669,9905064790909), powerIntervalFromScaled (9367113958441259/8000000000000000:ℚ) (12587662513589,12591861145588)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575), powerIntervalFromScaled (81600623069/51394944000:ℚ) (27269525338762,27395883412234)⟩,⟨powerIntervalFromScaled (832845613445992673/1000000000000000000:ℚ) (7655230690649,7658191131069), powerIntervalFromScaled (1009583889706258421/1000000000000000000:ℚ) (10140108468114,10140312924045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447)⟩,⟨powerIntervalFromScaled (678723540391192673/1000000000000000000:ℚ) (5677171871161,5681824643611), powerIntervalFromScaled (844122611927558421/1000000000000000000:ℚ) (7807123215785,7809920350873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883)⟩,⟨powerIntervalFromScaled (1046198770906492673/1000000000000000000:ℚ) (10680990958523,10682010729063), powerIntervalFromScaled (1229539796971158421/1000000000000000000:ℚ) (13517890248291,13523796362419)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (81600623069/51394944000:ℚ) (27269525338762,27395883412234), powerIntervalFromScaled (54894819941/34263296000:ℚ) (27810182066317,27941573182169)⟩,⟨powerIntervalFromScaled (182056553529729831/200000000000000000:ℚ) (8716930153511,8718662434403), powerIntervalFromScaled (1008094343442572461/1000000000000000000:ℚ) (10118292334529,10118464769189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26120238797194,26236064909194)⟩,⟨powerIntervalFromScaled (149263391888289831/200000000000000000:ℚ) (6521727137621,6525762311913), powerIntervalFromScaled (837543516145072461/1000000000000000000:ℚ) (7718393414508,7721286470548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30011938089342,30164320987739)⟩,⟨powerIntervalFromScaled (225636151750989831/200000000000000000:ℚ) (11923550896225,11926591186529), powerIntervalFromScaled (1230369123999572461/1000000000000000000:ℚ) (13531192646513,13537123867688)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (54894819941/34263296000:ℚ) (27810182066317,27941573182169), powerIntervalFromScaled (41541918377/25697472000:ℚ) (28356566110879,28493093255170)⟩,⟨powerIntervalFromScaled (186939277932975993/200000000000000000:ℚ) (9060552822586,9061846389362), powerIntervalFromScaled (1034202164505245943/1000000000000000000:ℚ) (10502802203141,10503548883629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26120238797194,26236064909194), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596)⟩,⟨powerIntervalFromScaled (153140412550515993/200000000000000000:ℚ) (6770662428939,6774484397874), powerIntervalFromScaled (858489075647845943/1000000000000000000:ℚ) (8001986275532,8004567661793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30011938089342,30164320987739), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187)⟩,⟨powerIntervalFromScaled (230974398393475993/200000000000000000:ℚ) (12337270892237,12341026669420), powerIntervalFromScaled (1258799514906945943/1000000000000000000:ℚ) (13989693610175,13996501690155)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (41541918377/25697472000:ℚ) (28356566110879,28493093255170), powerIntervalFromScaled (167650887193/102789888000:ℚ) (28908686208972,29050453048433)⟩,⟨powerIntervalFromScaled (959007992499580573/1000000000000000000:ℚ) (9406874988848,9407707336450), powerIntervalFromScaled (212042820466001847/200000000000000000:ℚ) (10890354231246,10891700377304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27116032731005,27240970965995)⟩,⟨powerIntervalFromScaled (784913864068580573/1000000000000000000:ℚ) (7020254811285,7023849724558), powerIntervalFromScaled (175853178817241847/200000000000000000:ℚ) (8286462711703,8288716859222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304)⟩,⟨powerIntervalFromScaled (1181464634916680573/1000000000000000000:ℚ) (12753848182091,12758344739348), powerIntervalFromScaled (257427538503421847/200000000000000000:ℚ) (14451459477677,14459172714812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (167650887193/102789888000:ℚ) (28908686208972,29050453048433), powerIntervalFromScaled (28189016813/17131648000:ℚ) (29466551032632,29613661910474)⟩,⟨powerIntervalFromScaled (983216261179888219/1000000000000000000:ℚ) (9755769244213,9756118313844), powerIntervalFromScaled (1086128711219834173/1000000000000000000:ℚ) (11280818282827,11282788645128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27116032731005,27240970965995), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667)⟩,⟨powerIntervalFromScaled (803950913383188219/1000000000000000000:ℚ) (7270369888683,7273724399221), powerIntervalFromScaled (899872381239134173/1000000000000000000:ℚ) (8571683771073,8573595649932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700)⟩,⟨powerIntervalFromScaled (1207957347644688219/1000000000000000000:ℚ) (13173159442895,13178421592492), powerIntervalFromScaled (1315382184942434173/1000000000000000000:ℚ) (14916363027018,14925009217070)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (28189016813/17131648000:ℚ) (29466551032632,29613661910474), powerIntervalFromScaled (170617314563/102789888000:ℚ) (30030169190445,30182729122233)⟩,⟨powerIntervalFromScaled (40292796331937123/40000000000000000:ℚ) (10106955672856,10107111494742), powerIntervalFromScaled (1111944575972880667/1000000000000000000:ℚ) (11674067392156,11676686253083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690)⟩,⟨powerIntervalFromScaled (32912471577529123/40000000000000000:ℚ) (7520876907472,7523978168243), powerIntervalFromScaled (920306978618580667/1000000000000000000:ℚ) (8857513985229,8859069101549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523)⟩,⟨powerIntervalFromScaled (49373952726261123/40000000000000000:ℚ) (13595084113506,13601136188193), powerIntervalFromScaled (1343531551201880667/1000000000000000000:ℚ) (15384279723315,15393886160509)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (170617314563/102789888000:ℚ) (30030169190445,30182729122233), powerIntervalFromScaled (21512566031/12848736000:ℚ) (30599549228565,30757663898150)⟩,⟨powerIntervalFromScaled (1031317672972733433/1000000000000000000:ℚ) (10460098888020,10460780770869), powerIntervalFromScaled (568830155359764189/500000000000000000:ℚ) (12069977589815,12073268764375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788)⟩,⟨powerIntervalFromScaled (841495098661033433/1000000000000000000:ℚ) (7771648561124,7774484221755), powerIntervalFromScaled (470284079141664189/500000000000000000:ℚ) (9143821191700,9145005584463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523), powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435)⟩,⟨powerIntervalFromScaled (1260637761370733433/1000000000000000000:ℚ) (14019504257016,14026370111524), powerIntervalFromScaled (685792190024014189/500000000000000000:ℚ) (15855087589473,15865681067652)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (21512566031/12848736000:ℚ) (30599549228565,30757663898150), powerIntervalFromScaled (3403602783/2015488000:ℚ) (31174699631700,31338475387207)⟩,⟨powerIntervalFromScaled (527604159930709271/500000000000000000:ℚ) (10815430383782,10816659054248), powerIntervalFromScaled (36352329931979109/31250000000000000:ℚ) (12468427743375,12472414580245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167)⟩,⟨powerIntervalFromScaled (429999737079609271/500000000000000000:ℚ) (8022560812554,8025119015784), powerIntervalFromScaled (30020450678729109/31250000000000000:ℚ) (9430476371672,9431276609385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558)⟩,⟨powerIntervalFromScaled (643411459062809271/500000000000000000:ℚ) (14446304433884,14454007446516), powerIntervalFromScaled (341684396693953/244140625000000:ℚ) (16328667086589,16340273900459)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (3403602783/2015488000:ℚ) (31174699631700,31338475387207), powerIntervalFromScaled (348650697551/205579776000:ℚ) (31464441355057,31631087740575)⟩,⟨powerIntervalFromScaled (547971398678450697/500000000000000000:ℚ) (11429815260796,11432029026223), powerIntervalFromScaled (579688746751233289/500000000000000000:ℚ) (12407543679159,12411423005907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29430209428125,29576970666964)⟩,⟨powerIntervalFromScaled (447637866946500697/500000000000000000:ℚ) (8507796549270,8509786302163), powerIntervalFromScaled (476982893070683289/500000000000000000:ℚ) (9334711695945,9335641690611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953)⟩,⟨powerIntervalFromScaled (664927606681600697/500000000000000000:ℚ) (15156375313939,15165511430124), powerIntervalFromScaled (698406942770133289/500000000000000000:ℚ) (16282303933826,16293810652429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (348650697551/205579776000:ℚ) (31464441355057,31631087740575), powerIntervalFromScaled (87533477809/51394944000:ℚ) (31755628824080,31925172673958)⟩,⟨powerIntervalFromScaled (138495601320914859/125000000000000000:ℚ) (11613168377361,11615685536131), powerIntervalFromScaled (1171946872089375457/1000000000000000000:ℚ) (12604251601007,12608479830265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29430209428125,29576970666964), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316)⟩,⟨powerIntervalFromScaled (113067702234264859/125000000000000000:ℚ) (8636734035678,8638565915755), powerIntervalFromScaled (963725184025175457/1000000000000000000:ℚ) (9474545224300,9475285277631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411)⟩,⟨powerIntervalFromScaled (167878421083577359/125000000000000000:ℚ) (15375858981798,15385447953626), powerIntervalFromScaled (1410555807834675457/1000000000000000000:ℚ) (16516496201502,16528510477727)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (87533477809/51394944000:ℚ) (31755628824080,31925172673958), powerIntervalFromScaled (117205708307/68526592000:ℚ) (32048263082505,32220731313021)⟩,⟨powerIntervalFromScaled (1119959549281032367/1000000000000000000:ℚ) (11797017305488,11799842897250), powerIntervalFromScaled (37015310840174839/31250000000000000:ℚ) (12801515002001,12806097594750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29958367360754,30110230358051)⟩,⟨powerIntervalFromScaled (913762192350232367/1000000000000000000:ℚ) (8765646676038,8767317932425), powerIntervalFromScaled (30419995355893589/31250000000000000:ℚ) (9614387460193,9614934577658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426)⟩,⟨powerIntervalFromScaled (1356173067815532367/1000000000000000000:ℚ) (15595888535178,15605936055700), powerIntervalFromScaled (5563563695414433/3906250000000000:ℚ) (16751301218199,16763829221725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (117205708307/68526592000:ℚ) (32048263082505,32220731313021), powerIntervalFromScaled (176550169303/102789888000:ℚ) (32342345170400,32517764779526)⟩,⟨powerIntervalFromScaled (1131926866917539121/1000000000000000000:ℚ) (11981348294133,11984487303165), powerIntervalFromScaled (119700655919066107/100000000000000000:ℚ) (12999319756081,13004262116051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29958367360754,30110230358051), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803)⟩,⟨powerIntervalFromScaled (922937294742439121/1000000000000000000:ℚ) (8894520004336,8896027947200), powerIntervalFromScaled (98310961231836107/100000000000000000:ℚ) (9754223429758,9754574680856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815)⟩,⟨powerIntervalFromScaled (1369292161392039121/1000000000000000000:ℚ) (15816450337176,15826962039978), powerIntervalFromScaled (143796321841956107/100000000000000000:ℚ) (16986704941544,16999752780728)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (176550169303/102789888000:ℚ) (32342345170400,32517764779526), powerIntervalFromScaled (354583552291/205579776000:ℚ) (32637876124201,32816274191363)⟩,⟨powerIntervalFromScaled (1143866618303731053/1000000000000000000:ℚ) (12166147742185,12169605097502), powerIntervalFromScaled (9449191811130753/7812500000000000:ℚ) (13197651884709,13202959358475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30491593930738,30648651598032)⟩,⟨powerIntervalFromScaled (932066763945631053/1000000000000000000:ℚ) (9023339723526,9024681723822), powerIntervalFromScaled (31022946640363637/31250000000000000:ℚ) (9894038325596,9894190843614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751)⟩,⟨powerIntervalFromScaled (1382384501415431053/1000000000000000000:ℚ) (16037530881510,16048512340827), powerIntervalFromScaled (5670423378373189/3906250000000000:ℚ) (17222693458449,17236267180421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (354583552291/205579776000:ℚ) (32637876124201,32816274191363), powerIntervalFromScaled (14836115249/8565824000:ℚ) (32934856976736,33116260662575)⟩,⟨powerIntervalFromScaled (231155731929950717/200000000000000000:ℚ) (12351402194857,12355182770313), powerIntervalFromScaled (954656069611037/781250000000000:ℚ) (13396497553383,13402175430453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30491593930738,30648651598032), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047)⟩,⟨powerIntervalFromScaled (188230088060690717/200000000000000000:ℚ) (9152091701855,9153265191076), powerIntervalFromScaled (195764398271353/195312500000000:ℚ) (10033768485020,10033817503252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783)⟩,⟨powerIntervalFromScaled (279089988261490717/200000000000000000:ℚ) (16259116789731,16270573520566), powerIntervalFromScaled (1144740349002287/781250000000000:ℚ) (17459252982403,17473358573162)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (14836115249/8565824000:ℚ) (32934856976736,33116260662575), powerIntervalFromScaled (357549979661/205579776000:ℚ) (33233288757254,33417725303394)⟩,⟨powerIntervalFromScaled (1167662848524904927/1000000000000000000:ℚ) (12537098340196,12541206954598), powerIntervalFromScaled (1234396056805564937/1000000000000000000:ℚ) (13595843068286,13601896581193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31029896148456,31192241946032)⟩,⟨powerIntervalFromScaled (950188165583704927/1000000000000000000:ℚ) (9280761969338,9281764439253), powerIntervalFromScaled (1011847721069364937/1000000000000000000:ℚ) (10173293183477,10173546477812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865)⟩,⟨powerIntervalFromScaled (1408488335870004927/1000000000000000000:ℚ) (16481194808540,16493132266778), powerIntervalFromScaled (1478880846852664937/1000000000000000000:ℚ) (17696369850844,17711013235357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (357549979661/205579776000:ℚ) (33233288757254,33417725303394), powerIntervalFromScaled (179516596673/102789888000:ℚ) (33533172491449,33720669220263)⟩,⟨powerIntervalFromScaled (589759521917243219/500000000000000000:ℚ) (12723223005741,12727664422961), powerIntervalFromScaled (1246805262160437711/1000000000000000000:ℚ) (13795674873041,13802109197441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31029896148456,31192241946032), powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067)⟩,⟨powerIntervalFromScaled (479589891477343219/500000000000000000:ℚ) (9409336714375,9410165716771), powerIntervalFromScaled (1021336128540837711/1000000000000000000:ℚ) (10312750673415,10313210920653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865), powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383)⟩,⟨powerIntervalFromScaled (710749770630743219/500000000000000000:ℚ) (16703751807182,16716175389713), powerIntervalFromScaled (1492467829572437711/1000000000000000000:ℚ) (17934030522637,17949217564943)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (179516596673/102789888000:ℚ) (33533172491449,33720669220263), powerIntervalFromScaled (120172135677/68526592000:ℚ) (33834509201493,34025093515870)⟩,⟨powerIntervalFromScaled (595673552898020109/500000000000000000:ℚ) (12909763155288,12914542084378), powerIntervalFromScaled (1259187233810450761/1000000000000000000:ℚ) (13995979545609,14002799800380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152)⟩,⟨powerIntervalFromScaled (484062568480520109/500000000000000000:ℚ) (9537802280479,9538455426897), powerIntervalFromScaled (1030778773338650761/1000000000000000000:ℚ) (10452126842162,10452796656294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183)⟩,⟨powerIntervalFromScaled (717241707486820109/500000000000000000:ℚ) (16926774774944,16939689819780), powerIntervalFromScaled (1506028440641750761/1000000000000000000:ℚ) (18172221575630,18187958078937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (120172135677/68526592000:ℚ) (33834509201493,34025093515870), powerIntervalFromScaled (90499905179/51394944000:ℚ) (34137299906056,34330999289174)⟩,⟨powerIntervalFromScaled (1203146895918629311/1000000000000000000:ℚ) (13096705885813,13101826981121), powerIntervalFromScaled (635770910896862467/500000000000000000:ℚ) (14196743795295,14203955042636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227)⟩,⟨powerIntervalFromScaled (977024073502229311/1000000000000000000:ℚ) (9666145163163,9666620124635), powerIntervalFromScaled (520087744349512467/500000000000000000:ℚ) (10591407726924,10592289659383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592)⟩,⟨powerIntervalFromScaled (1447439815809529311/1000000000000000000:ℚ) (17150250818734,17163662605134), powerIntervalFromScaled (759781263617762467/500000000000000000:ℚ) (18410929704284,18427221411081)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (90499905179/51394944000:ℚ) (34137299906056,34330999289174), powerIntervalFromScaled (363482834401/205579776000:ℚ) (34441545620338,34638387635430)⟩,⟨powerIntervalFromScaled (1214918276979577449/1000000000000000000:ℚ) (13284038424464,13289506285748), powerIntervalFromScaled (1283868877518457823/1000000000000000000:ℚ) (14397954459849,14405561705383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195)⟩,⟨powerIntervalFromScaled (985876439808777449/1000000000000000000:ℚ) (9794352006907,9794646513686), powerIntervalFromScaled (1049526109294957823/1000000000000000000:ℚ) (10730579511864,10731676051781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446)⟩,⟨powerIntervalFromScaled (1460368603860677449/1000000000000000000:ℚ) (17374167160726,17388080909319), powerIntervalFromScaled (1533069937920057823/1000000000000000000:ℚ) (18650141717389,18666994309544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (363482834401/205579776000:ℚ) (34441545620338,34638387635430), powerIntervalFromScaled (60827674681/34263296000:ℚ) (34747247356091,34947259646222)⟩,⟨powerIntervalFromScaled (76666319562791511/62500000000000000:ℚ) (13471748125700,13477567298255), powerIntervalFromScaled (648084126870650909/500000000000000000:ℚ) (14599598502701,14607606695580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947)⟩,⟨powerIntervalFromScaled (62167630276366511/62500000000000000:ℚ) (9922409602277,9922521443564), powerIntervalFromScaled (529415235606900909/500000000000000000:ℚ) (10869628525318,10870942099778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118)⟩,⟨powerIntervalFromScaled (92079352530435261/62500000000000000:ℚ) (17598511136114,17612932009021), powerIntervalFromScaled (773275261315450909/500000000000000000:ℚ) (18889844535866,18907263634739)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (60827674681/34263296000:ℚ) (34747247356091,34947259646222), powerIntervalFromScaled (366449261771/205579776000:ℚ) (35054406121646,35257616409486)⟩,⟨powerIntervalFromScaled (61918763462320891/50000000000000000:ℚ) (13659822468511,13665997443286), powerIntervalFromScaled (261687960908768001/200000000000000000:ℚ) (14801663010260,14810077043270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32675326091553,32854102483381)⟩,⟨powerIntervalFromScaled (50172042858565891/50000000000000000:ℚ) (10050231906793,10050304883118), powerIntervalFromScaled (213617682386668001/200000000000000000:ℚ) (11008541237080,11010074211381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118), powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536)⟩,⟨powerIntervalFromScaled (74307139414725891/50000000000000000:ℚ) (17823270190902,17838203291865), powerIntervalFromScaled (312000826529768001/200000000000000000:ℚ) (19130025190603,19148016357152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (366449261771/205579776000:ℚ) (35054406121646,35257616409486), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35363022921940,35569459009540)⟩,⟨powerIntervalFromScaled (625030306082187231/500000000000000000:ℚ) (13848249053747,13854784267468), powerIntervalFromScaled (660341692655614031/500000000000000000:ℚ) (15004135189337,15012959899007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32675326091553,32854102483381), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (506076304577537231/500000000000000000:ℚ) (10177765036220,10178024923865), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (749493955557937231/500000000000000000:ℚ) (18048431879791,18063882254297), powerIntervalFromScaled (786715310289364031/500000000000000000:ℚ) (19370670820403,19389239555293)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (3518156803/12848736000:ℚ) (593815368800,601557139763)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (523416641681558421/1000000000000000000:ℚ) (3884044301524,3889363212756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/12848736000:ℚ) (593815368800,601557139763), powerIntervalFromScaled (1963766233/5139494400:ℚ) (1227804645077,1239674243909)⟩,⟨powerIntervalFromScaled (24979554912278703/62500000000000000:ℚ) (2619138396457,2624220975713), powerIntervalFromScaled (663538602651755381/1000000000000000000:ℚ) (5492586210970,5497350641327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769), powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614)⟩,⟨powerIntervalFromScaled (27279968732872453/62500000000000000:ℚ) (2978849587830,2984074448809), powerIntervalFromScaled (687311206005955381/1000000000000000000:ℚ) (5782410507201,5786995716272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785), powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124)⟩,⟨powerIntervalFromScaled (26468328860934953/62500000000000000:ℚ) (2850272407165,2855454053979), powerIntervalFromScaled (681979575288555381/1000000000000000000:ℚ) (5717001575833,5721629106557)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/5139494400:ℚ) (1227804645077,1239674243909), powerIntervalFromScaled (22420179889/51394944000:ℚ) (1639029448175,1652683037111)⟩,⟨powerIntervalFromScaled (555744925021418643/1000000000000000000:ℚ) (4239421656264,4244689439721), powerIntervalFromScaled (42700328524070873/62500000000000000:ℚ) (5732017556865,5736635467031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1206096099745,1217855487909)⟩,⟨powerIntervalFromScaled (599227679941618643/1000000000000000000:ℚ) (4732598251281,4737724325160), powerIntervalFromScaled (44987467837877123/62500000000000000:ℚ) (6186006819410,6190307665679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155)⟩,⟨powerIntervalFromScaled (581082641617018643/1000000000000000000:ℚ) (4524720676252,4529916021762), powerIntervalFromScaled (44180940628545873/62500000000000000:ℚ) (6024669870974,6029089103390)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (22420179889/51394944000:ℚ) (1639029448175,1652683037111), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119)⟩,⟨powerIntervalFromScaled (147774606341705219/250000000000000000:ℚ) (4639101823406,4644260723353), powerIntervalFromScaled (28597328788437299/40000000000000000:ℚ) (6125008715099,6129355044710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1206096099745,1217855487909), powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294)⟩,⟨powerIntervalFromScaled (160352602187330219/250000000000000000:ℚ) (5227073242358,5231982468888), powerIntervalFromScaled (30329062182157299/40000000000000000:ℚ) (6674316845145,6678222927989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (154291656065130219/250000000000000000:ℚ) (4940986766672,4946030137992), powerIntervalFromScaled (29606719963301299/40000000000000000:ℚ) (6443381637311,6447481094108)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119), powerIntervalFromScaled (10637582491/20557977600:ℚ) (2378046619020,2393766245581)⟩,⟨powerIntervalFromScaled (318864312330270029/500000000000000000:ℚ) (5183300369678,5188231620366), powerIntervalFromScaled (699978603345937229/1000000000000000000:ℚ) (5938752901552,5943232639351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294), powerIntervalFromScaled (927505853/2015488000:ℚ) (1841626026272,1855974818305)⟩,⟨powerIntervalFromScaled (345753883694070029/500000000000000000:ℚ) (5834059100435,5838610134619), powerIntervalFromScaled (750133805740337229/1000000000000000000:ℚ) (6570508566221,6574503026863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833)⟩,⟨powerIntervalFromScaled (331927639717670029/500000000000000000:ℚ) (5496415994201,5501178197989), powerIntervalFromScaled (725973331651937229/1000000000000000000:ℚ) (6263669135267,6267910815024)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (10637582491/20557977600:ℚ) (2378046619020,2393766245581), powerIntervalFromScaled (27985215007/51394944000:ℚ) (2657651228126,2673855318493)⟩,⟨powerIntervalFromScaled (642467136555851899/1000000000000000000:ℚ) (5239658149877,5244560946037), powerIntervalFromScaled (5499074257093559/7812500000000000:ℚ) (5987187382984,5991633231095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1841626026272,1855974818305), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082)⟩,⟨powerIntervalFromScaled (699746280696951899/1000000000000000000:ℚ) (5935873724618,5940355459041), powerIntervalFromScaled (2959076422588967/3906250000000000:ℚ) (6665279020076,6669192890625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833), powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907)⟩,⟨powerIntervalFromScaled (668442168714451899/1000000000000000000:ℚ) (5551982613887,5556712079376), powerIntervalFromScaled (22810918390408611/31250000000000000:ℚ) (6313846451513,6318049162526)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (27985215007/51394944000:ℚ) (2657651228126,2673855318493), powerIntervalFromScaled (58752947573/102789888000:ℚ) (2954151756259,2970721975075)⟩,⟨powerIntervalFromScaled (643069942190436277/1000000000000000000:ℚ) (5246841428824,5251740535018), powerIntervalFromScaled (703669205132025311/1000000000000000000:ℚ) (5984549581085,5988997289501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028)⟩,⟨powerIntervalFromScaled (703880488895136277/1000000000000000000:ℚ) (5987174758260,5991620615279), powerIntervalFromScaled (760833102019225311/1000000000000000000:ℚ) (6707860984201,6711738008244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079)⟩,⟨powerIntervalFromScaled (668679459290036277/1000000000000000000:ℚ) (5554861999269,5559589746317), powerIntervalFromScaled (729599796393125311/1000000000000000000:ℚ) (6309429582976,6313635747431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (58752947573/102789888000:ℚ) (2954151756259,2970721975075), powerIntervalFromScaled (15383866283/25697472000:ℚ) (3267696453101,3284505215056)⟩,⟨powerIntervalFromScaled (159887955188281503/250000000000000000:ℚ) (5204961904126,5209882322438), powerIntervalFromScaled (349679315804214671/500000000000000000:ℚ) (5931070566263,5935555627039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028), powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321)⟩,⟨powerIntervalFromScaled (175980965706656503/250000000000000000:ℚ) (5987713719448,5992159196161), powerIntervalFromScaled (380038915098464671/500000000000000000:ℚ) (6698135794101,6702021267953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079), powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657)⟩,⟨powerIntervalFromScaled (166144589023256503/250000000000000000:ℚ) (5505163797545,5509920901045), powerIntervalFromScaled (362468713515314671/500000000000000000:ℚ) (6250616909064,6254868630383)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/25697472000:ℚ) (3267696453101,3284505215056), powerIntervalFromScaled (64317982691/102789888000:ℚ) (3598427914725,3615338673899)⟩,⟨powerIntervalFromScaled (19747807642103759/31250000000000000:ℚ) (5114594430317,5119559170193), powerIntervalFromScaled (172742361042417929/250000000000000000:ℚ) (5827425665352,5831981125885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962)⟩,⟨powerIntervalFromScaled (5467908445632971/7812500000000000:ℚ) (5937683056934,5942163536874), powerIntervalFromScaled (188819007679417929/250000000000000000:ℚ) (6636410087477,6640348714973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815)⟩,⟨powerIntervalFromScaled (20504767773616259/31250000000000000:ℚ) (5403501340010,5408316467328), powerIntervalFromScaled (178994534101317929/250000000000000000:ℚ) (6138090548739,6142427197552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (64317982691/102789888000:ℚ) (3598427914725,3615338673899), powerIntervalFromScaled (15788353/24185856:ℚ) (3946483541105,3963351059189)⟩,⟨powerIntervalFromScaled (310111795965320643/500000000000000000:ℚ) (4976779640498,4981807512274), powerIntervalFromScaled (678524316366779289/1000000000000000000:ℚ) (5674737700677,5679392002687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453)⟩,⟨powerIntervalFromScaled (345902113952120643/500000000000000000:ℚ) (5837713222456,5842261813663), powerIntervalFromScaled (746449119346679289/1000000000000000000:ℚ) (6523414297658,6527448072608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377)⟩,⟨powerIntervalFromScaled (321709250505920643/500000000000000000:ℚ) (5250996414832,5255893380165), powerIntervalFromScaled (702741016904479289/1000000000000000000:ℚ) (5973021249471,5977477068479)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/24185856:ℚ) (3946483541105,3963351059189), powerIntervalFromScaled (9083191921/12848736000:ℚ) (4695093276532,4711405058447)⟩,⟨powerIntervalFromScaled (566181576219778597/1000000000000000000:ℚ) (4356226462461,4361467844658), powerIntervalFromScaled (339062819668685033/500000000000000000:ℚ) (5669867550970,5674524908702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658)⟩,⟨powerIntervalFromScaled (645078077098678597/1000000000000000000:ℚ) (5270793569856,5275680269442), powerIntervalFromScaled (374849166998835033/500000000000000000:ℚ) (6564937200681,6568936337821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377), powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293)⟩,⟨powerIntervalFromScaled (586636968335178597/1000000000000000000:ℚ) (4588040346460,4593216026433), powerIntervalFromScaled (350662538259785033/500000000000000000:ℚ) (5955448427500,5959916547690)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/12848736000:ℚ) (4695093276532,4711405058447), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (329090336173512769/500000000000000000:ℚ) (5427917036127,5432718478644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (368567005365162769/500000000000000000:ℚ) (6404835016845,6408965596644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (339328551653212769/500000000000000000:ℚ) (5676360089136,5681013371854)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13290046645990,13307477845325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13290046645990,13307477845325), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (380824135911035033/500000000000000000:ℚ) (6718362438491,6722230315371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (293606169823635033/500000000000000000:ℚ) (4594615465972,4599789031123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (426101261988535033/500000000000000000:ℚ) (7916530645290,7919207500893)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (72505495951/51394944000:ℚ) (21101224151345,21173963308940)⟩,⟨powerIntervalFromScaled (121770735675780219/250000000000000000:ℚ) (3496561196850,3501882007312), powerIntervalFromScaled (29634099816897299/40000000000000000:ℚ) (6452088199875,6456180580658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994), powerIntervalFromScaled (927505853/685265920:ℚ) (19286917796992,19345386225791)⟩,⟨powerIntervalFromScaled (78484799524580219/250000000000000000:ℚ) (1840675077172,1845188539615), powerIntervalFromScaled (22319791484301299/40000000000000000:ℚ) (4264516885265,4269779384852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042)⟩,⟨powerIntervalFromScaled (144234464793505219/250000000000000000:ℚ) (4477651146064,4482860280578), powerIntervalFromScaled (33905923977305299/40000000000000000:ℚ) (7854801610904,7857546600333)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (72505495951/51394944000:ℚ) (21101224151345,21173963308940), powerIntervalFromScaled (7528801351/5139494400:ℚ) (22898013511628,22985600897669)⟩,⟨powerIntervalFromScaled (575755643867018643/1000000000000000000:ℚ) (4464254004472,4469466933140), powerIntervalFromScaled (53072863166233373/62500000000000000:ℚ) (7875355186264,7878077567149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19286917796992,19345386225791), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631)⟩,⟨powerIntervalFromScaled (394325008431718643/1000000000000000000:ℚ) (2568100840693,2573157651497), powerIntervalFromScaled (41114169659745873/62500000000000000:ℚ) (5423653349696,5428457193442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042)⟩,⟨powerIntervalFromScaled (681684113074818643/1000000000000000000:ℚ) (5713383688313,5718013528454), powerIntervalFromScaled (60833456131064623/62500000000000000:ℚ) (9612878982166,9613428196589)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (7528801351/5139494400:ℚ) (22898013511628,22985600897669), powerIntervalFromScaled (153358544579/102789888000:ℚ) (23826154872586,23921672274190)⟩,⟨powerIntervalFromScaled (710015891093608547/1000000000000000000:ℚ) (6063564595614,6067955853050), powerIntervalFromScaled (859707366950755381/1000000000000000000:ℚ) (8018580449903,8021143144093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21886512124326,21965656661921)⟩,⟨powerIntervalFromScaled (520242977365108547/1000000000000000000:ℚ) (3849689350802,3855010776466), powerIntervalFromScaled (664105805723855381/1000000000000000000:ℚ) (5499446371986,5504206811231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25147421199589,25254515894434)⟩,⟨powerIntervalFromScaled (833129825257708547/1000000000000000000:ℚ) (7659047228523,7662003618639), powerIntervalFromScaled (992991728975155381/1000000000000000000:ℚ) (9897786641060,9897933791741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (153358544579/102789888000:ℚ) (23826154872586,23921672274190), powerIntervalFromScaled (78070531069/51394944000:ℚ) (24774210198818,24878001258069)⟩,⟨powerIntervalFromScaled (75480862966369933/100000000000000000:ℚ) (6630411419976,6634355168954), powerIntervalFromScaled (227478736939849547/250000000000000000:ℚ) (8711785198956,8713523901715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21886512124326,21965656661921), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713)⟩,⟨powerIntervalFromScaled (56084435483769933/100000000000000000:ℚ) (4296368280967,4301623766644), powerIntervalFromScaled (177509175605949547/250000000000000000:ℚ) (6063824230019,6068215299498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25147421199589,25254515894434), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182)⟩,⟨powerIntervalFromScaled (88693526236399933/100000000000000000:ℚ) (8392261008362,8394389826579), powerIntervalFromScaled (263150287042674547/250000000000000000:ℚ) (10776472122317,10777640006199)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (78070531069/51394944000:ℚ) (24774210198818,24878001258069), powerIntervalFromScaled (158923579697/102789888000:ℚ) (25742240459396,25854653524657)⟩,⟨powerIntervalFromScaled (399484692472144659/500000000000000000:ℚ) (7204654371748,7208073268515), powerIntervalFromScaled (239882223414253077/250000000000000000:ℚ) (9414340032327,9415162232914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246)⟩,⟨powerIntervalFromScaled (300400272597894659/500000000000000000:ℚ) (4750755969684,4755875356991), powerIntervalFromScaled (188839989353978077/250000000000000000:ℚ) (6637487391541,6641425098437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624)⟩,⟨powerIntervalFromScaled (470195123344144659/500000000000000000:ℚ) (9141294674233,9142482395710), powerIntervalFromScaled (277976280888428077/250000000000000000:ℚ) (11673463193456,11676081043095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (158923579697/102789888000:ℚ) (25742240459396,25854653524657), powerIntervalFromScaled (1189015421/755808000:ℚ) (26730305728078,26851693796418)⟩,⟨powerIntervalFromScaled (52655271807934953/62500000000000000:ℚ) (7784998671742,7787819861538), powerIntervalFromScaled (8068268713842859/8000000000000000:ℚ) (10124724062572,10124905930501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835)⟩,⟨powerIntervalFromScaled (40006121240991203/62500000000000000:ℚ) (5211455931863,5216373077251), powerIntervalFromScaled (6400481284576459/8000000000000000:ℚ) (7219027606785,7222432494822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166)⟩,⟨powerIntervalFromScaled (62092631734247453/62500000000000000:ℚ) (9904927871669,9905064790909), powerIntervalFromScaled (9367113958441259/8000000000000000:ℚ) (12587662513589,12591861145588)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (1189015421/755808000:ℚ) (26730305728078,26851693796418), powerIntervalFromScaled (326194712071/205579776000:ℚ) (27231870025734,27357879406904)⟩,⟨powerIntervalFromScaled (182729917458719519/200000000000000000:ℚ) (8764068716488,8765741955642), powerIntervalFromScaled (1005783489173258421/1000000000000000000:ℚ) (10084476450799,10084599386171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25144502765363,25251571526052)⟩,⟨powerIntervalFromScaled (141406559480219519/200000000000000000:ℚ) (6026384935938,6030802942431), powerIntervalFromScaled (795152701088058421/1000000000000000000:ℚ) (7154432831335,7157900350021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28890825468350,29032422034059)⟩,⟨powerIntervalFromScaled (214901605583279519/200000000000000000:ℚ) (11105190795471,11106877921690), powerIntervalFromScaled (1173237751888758421/1000000000000000000:ℚ) (12624508606807,12628773020385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (326194712071/205579776000:ℚ) (27231870025734,27357879406904), powerIntervalFromScaled (32897722963/20557977600:ℚ) (27738465211796,27869185873082)⟩,⟨powerIntervalFromScaled (935496760049292673/1000000000000000000:ℚ) (9071888835592,9073167604410), powerIntervalFromScaled (257305590662103379/250000000000000000:ℚ) (10429113294839,10429748318764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25144502765363,25251571526052), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447)⟩,⟨powerIntervalFromScaled (726760034012192673/1000000000000000000:ℚ) (6273587190607,6277821213738), powerIntervalFromScaled (204107709696228379/250000000000000000:ℚ) (7435826758871,7439015373872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28890825468350,29032422034059), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883)⟩,⟨powerIntervalFromScaled (1101392304310892673/1000000000000000000:ℚ) (11512814428065,11515165006910), powerIntervalFromScaled (300462005957128379/250000000000000000:ℚ) (13076086635888,13081169800143)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (32897722963/20557977600:ℚ) (27738465211796,27869185873082), powerIntervalFromScaled (331759747189/205579776000:ℚ) (28250098556136,28385621030451)⟩,⟨powerIntervalFromScaled (191435350990409831/200000000000000000:ℚ) (9380646324810,9381514256341), powerIntervalFromScaled (1052499128270772461/1000000000000000000:ℚ) (10774948565567,10776114076392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26120238797194,26236064909194)⟩,⟨powerIntervalFromScaled (149263391888289831/200000000000000000:ℚ) (6521727137621,6525762311913), powerIntervalFromScaled (837543516145072461/1000000000000000000:ℚ) (7718393414508,7721286470548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30011938089342,30164320987739)⟩,⟨powerIntervalFromScaled (225636151750989831/200000000000000000:ℚ) (11923550896225,11926591186529), powerIntervalFromScaled (1230369123999572461/1000000000000000000:ℚ) (13531192646513,13537123867688)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (331759747189/205579776000:ℚ) (28250098556136,28385621030451), powerIntervalFromScaled (83635566187/51394944000:ℚ) (28766777277765,28907192660351)⟩,⟨powerIntervalFromScaled (195737607729355993/200000000000000000:ℚ) (9690203308323,9690644593597), powerIntervalFromScaled (1075612105023345943/1000000000000000000:ℚ) (11121839816814,11123553621081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26120238797194,26236064909194), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596)⟩,⟨powerIntervalFromScaled (153140412550515993/200000000000000000:ℚ) (6770662428939,6774484397874), powerIntervalFromScaled (858489075647845943/1000000000000000000:ℚ) (8001986275532,8004567661793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30011938089342,30164320987739), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187)⟩,⟨powerIntervalFromScaled (230974398393475993/200000000000000000:ℚ) (12337270892237,12341026669420), powerIntervalFromScaled (1258799514906945943/1000000000000000000:ℚ) (13989693610175,13996501690155)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (83635566187/51394944000:ℚ) (28766777277765,28907192660351), powerIntervalFromScaled (337324782307/205579776000:ℚ) (29288508545617,29433908490786)⟩,⟨powerIntervalFromScaled (1000029109188180573/1000000000000000000:ℚ) (10000424623101,10000425238460), powerIntervalFromScaled (219711929313061847/200000000000000000:ℚ) (11469647830342,11471927145829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27116032731005,27240970965995)⟩,⟨powerIntervalFromScaled (784913864068580573/1000000000000000000:ℚ) (7020254811285,7023849724558), powerIntervalFromScaled (175853178817241847/200000000000000000:ℚ) (8286462711703,8288716859222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304)⟩,⟨powerIntervalFromScaled (1181464634916680573/1000000000000000000:ℚ) (12753848182091,12758344739348), powerIntervalFromScaled (257427538503421847/200000000000000000:ℚ) (14451459477677,14459172714812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (337324782307/205579776000:ℚ) (29288508545617,29433908490786), powerIntervalFromScaled (170053649933/102789888000:ℚ) (29815299479300,29965776197233)⟩,⟨powerIntervalFromScaled (1021198494844388219/1000000000000000000:ℚ) (10310723514480,10311180733750), powerIntervalFromScaled (1121340139895734173/1000000000000000000:ℚ) (11818236464490,11821097923391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27116032731005,27240970965995), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667)⟩,⟨powerIntervalFromScaled (803950913383188219/1000000000000000000:ℚ) (7270369888683,7273724399221), powerIntervalFromScaled (899872381239134173/1000000000000000000:ℚ) (8571683771073,8573595649932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700)⟩,⟨powerIntervalFromScaled (1207957347644688219/1000000000000000000:ℚ) (13173159442895,13178421592492), powerIntervalFromScaled (1315382184942434173/1000000000000000000:ℚ) (14916363027018,14925009217070)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (170053649933/102789888000:ℚ) (29815299479300,29965776197233), powerIntervalFromScaled (13715592697/8223191040:ℚ) (30347157149845,30502803403425)⟩,⟨powerIntervalFromScaled (41687790118609123/40000000000000000:ℚ) (10621413451244,10622341430267), powerIntervalFromScaled (1143952004092080667/1000000000000000000:ℚ) (12167472514838,12170932167070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690)⟩,⟨powerIntervalFromScaled (32912471577529123/40000000000000000:ℚ) (7520876907472,7523978168243), powerIntervalFromScaled (920306978618580667/1000000000000000000:ℚ) (8857513985229,8859069101549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523)⟩,⟨powerIntervalFromScaled (49373952726261123/40000000000000000:ℚ) (13595084113506,13601136188193), powerIntervalFromScaled (1343531551201880667/1000000000000000000:ℚ) (15384279723315,15393886160509)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (13715592697/8223191040:ℚ) (30347157149845,30502803403425), powerIntervalFromScaled (688562152409/411159552000:ℚ) (30614988208033,30773254187381)⟩,⟨powerIntervalFromScaled (53964188890177717/50000000000000000:ℚ) (11177263480439,11179066354792), powerIntervalFromScaled (569609669821314189/500000000000000000:ℚ) (12094113023231,12097445799299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28389071194378,28525905440347)⟩,⟨powerIntervalFromScaled (42888120377592717/50000000000000000:ℚ) (7992093596310,7994686102259), powerIntervalFromScaled (457242232469614189/500000000000000000:ℚ) (8775770172072,8777428698135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32618807726639,32797013239092)⟩,⟨powerIntervalFromScaled (63845253513077717/50000000000000000:ℚ) (14284176972150,14291559789462), powerIntervalFromScaled (670797622406864189/500000000000000000:ℚ) (15351947886012,15361487300624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (688562152409/411159552000:ℚ) (30614988208033,30773254187381), powerIntervalFromScaled (43209041873/25697472000:ℚ) (30884088580428,31044997682117)⟩,⟨powerIntervalFromScaled (1089799574731533433/1000000000000000000:ℚ) (11336477166573,11338538121625), powerIntervalFromScaled (1150246523791376241/1000000000000000000:ℚ) (12265257685237,12268887455818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28389071194378,28525905440347), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788)⟩,⟨powerIntervalFromScaled (867207873366033433/1000000000000000000:ℚ) (8120982289963,8123428541930), powerIntervalFromScaled (924420992958476241/1000000000000000000:ℚ) (8915415670182,8916896877923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32618807726639,32797013239092), powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435)⟩,⟨powerIntervalFromScaled (1290181526592133433/1000000000000000000:ℚ) (14501338013184,14509150317065), powerIntervalFromScaled (1355437214723176241/1000000000000000000:ℚ) (15583546047655,15593567726097)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (43209041873/25697472000:ℚ) (30884088580428,31044997682117), powerIntervalFromScaled (40831011031/24185856000:ℚ) (31154459137565,31318034826384)⟩,⟨powerIntervalFromScaled (275067869036441179/250000000000000000:ℚ) (11495728139691,11498050482792), powerIntervalFromScaled (18144226589703617/15625000000000000:ℚ) (12436481648463,12440412020421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788), powerIntervalFromScaled (223528910573/137053184000:ℚ) (28907113074807,29048864914873)⟩,⟨powerIntervalFromScaled (219152173814316179/250000000000000000:ℚ) (8249905770345,8252202770838), powerIntervalFromScaled (29197297205935359/31250000000000000:ℚ) (9055131511906,9056432148384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33214033557607,33398274042028)⟩,⟨powerIntervalFromScaled (325858034805916179/250000000000000000:ℚ) (14719100852919,14727348575387), powerIntervalFromScaled (21394600364147367/15625000000000000:ℚ) (15815814478417,15826324836576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (40831011031/24185856000:ℚ) (31154459137565,31318034826384), powerIntervalFromScaled (348454852543/205579776000:ℚ) (31426100747077,31592366555841)⟩,⟨powerIntervalFromScaled (555349655380709271/500000000000000000:ℚ) (11655001376355,11657588347084), powerIntervalFromScaled (58608554411857827/50000000000000000:ℚ) (12607769356977,12612003866479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (28907113074807,29048864914873), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167)⟩,⟨powerIntervalFromScaled (442982352242809271/500000000000000000:ℚ) (8378848855626,8380993669169), powerIntervalFromScaled (47208091763487827/50000000000000000:ℚ) (9194902019149,9196018896362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33214033557607,33398274042028), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558)⟩,⟨powerIntervalFromScaled (658328376382809271/500000000000000000:ℚ) (14937451302008,14946140315176), powerIntervalFromScaled (69152335120442827/50000000000000000:ℚ) (16048738589640,16059743981718)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (348454852543/205579776000:ℚ) (31426100747077,31592366555841), powerIntervalFromScaled (139938444529/82231910400:ℚ) (31699014273715,31867993803079)⟩,⟨powerIntervalFromScaled (560541454447300697/500000000000000000:ℚ) (11814282011750,11817136782170), powerIntervalFromScaled (591534049876433289/500000000000000000:ℚ) (12779105411957,12783647524708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29430209428125,29576970666964)⟩,⟨powerIntervalFromScaled (447637866946500697/500000000000000000:ℚ) (8507796549270,8509786302163), powerIntervalFromScaled (476982893070683289/500000000000000000:ℚ) (9334711695945,9335641690611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953)⟩,⟨powerIntervalFromScaled (664927606681600697/500000000000000000:ℚ) (15156375313939,15165511430124), powerIntervalFromScaled (698406942770133289/500000000000000000:ℚ) (16282303933826,16293810652429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (139938444529/82231910400:ℚ) (31699014273715,31867993803079), powerIntervalFromScaled (175618685051/102789888000:ℚ) (31973200579367,32144917497638)⟩,⟨powerIntervalFromScaled (141427762804139859/125000000000000000:ℚ) (11973555336475,11976681011382), powerIntervalFromScaled (1193921354457375457/1000000000000000000:ℚ) (12950474568568,12955327680041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29430209428125,29576970666964), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316)⟩,⟨powerIntervalFromScaled (113067702234264859/125000000000000000:ℚ) (8636734035678,8638565915755), powerIntervalFromScaled (963725184025175457/1000000000000000000:ℚ) (9474545224300,9475285277631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411)⟩,⟨powerIntervalFromScaled (167878421083577359/125000000000000000:ℚ) (15375858981798,15385447953626), powerIntervalFromScaled (1410555807834675457/1000000000000000000:ℚ) (16516496201502,16528510477727)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (175618685051/102789888000:ℚ) (31973200579367,32144917497638), powerIntervalFromScaled (705257257763/411159552000:ℚ) (32248660523085,32423138566031)⟩,⟨powerIntervalFromScaled (1141716724809732367/1000000000000000000:ℚ) (12132806793472,12136206410649), powerIntervalFromScaled (37647833505831089/31250000000000000:ℚ) (13121861732973,13127029168647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29958367360754,30110230358051)⟩,⟨powerIntervalFromScaled (913762192350232367/1000000000000000000:ℚ) (8765646676038,8767317932425), powerIntervalFromScaled (30419995355893589/31250000000000000:ℚ) (9614387460193,9614934577658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426)⟩,⟨powerIntervalFromScaled (1356173067815532367/1000000000000000000:ℚ) (15595888535178,15605936055700), powerIntervalFromScaled (5563563695414433/3906250000000000:ℚ) (16751301218199,16763829221725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (705257257763/411159552000:ℚ) (32248660523085,32423138566031), powerIntervalFromScaled (354019887661/205579776000:ℚ) (32525394961097,32702657931770)⟩,⟨powerIntervalFromScaled (1151966610975539121/1000000000000000000:ℚ) (12292021975054,12295698505529), powerIntervalFromScaled (121549587441506107/100000000000000000:ℚ) (13293251959459,13298736975061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29958367360754,30110230358051), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803)⟩,⟨powerIntervalFromScaled (922937294742439121/1000000000000000000:ℚ) (8894520004336,8896027947200), powerIntervalFromScaled (98310961231836107/100000000000000000:ℚ) (9754223429758,9754574680856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815)⟩,⟨powerIntervalFromScaled (1369292161392039121/1000000000000000000:ℚ) (15816450337176,15826962039978), powerIntervalFromScaled (143796321841956107/100000000000000000:ℚ) (16986704941544,16999752780728)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (354019887661/205579776000:ℚ) (32525394961097,32702657931770), powerIntervalFromScaled (710822292881/411159552000:ℚ) (32803404746834,32983476515381)⟩,⟨powerIntervalFromScaled (1162171597373431053/1000000000000000000:ℚ) (12451186620041,12455142968345), powerIntervalFromScaled (19159637253539631/15625000000000000:ℚ) (13464630447637,13470436229380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30491593930738,30648651598032)⟩,⟨powerIntervalFromScaled (932066763945631053/1000000000000000000:ℚ) (9023339723526,9024681723822), powerIntervalFromScaled (31022946640363637/31250000000000000:ℚ) (9894038325596,9894190843614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751)⟩,⟨powerIntervalFromScaled (1382384501415431053/1000000000000000000:ℚ) (16037530881510,16048512340827), powerIntervalFromScaled (5670423378373189/3906250000000000:ℚ) (17222693458449,17236267180421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (710822292881/411159552000:ℚ) (32803404746834,32983476515381), powerIntervalFromScaled (17840120261/10278988800:ℚ) (33082690730946,33265595234430)⟩,⟨powerIntervalFromScaled (234466304382610717/200000000000000000:ℚ) (12610286610999,12614525615427), powerIntervalFromScaled (7730582664297671/6250000000000000:ℚ) (13635982539768,13642112204600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30491593930738,30648651598032), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047)⟩,⟨powerIntervalFromScaled (188230088060690717/200000000000000000:ℚ) (9152091701855,9153265191076), powerIntervalFromScaled (195764398271353/195312500000000:ℚ) (10033768485020,10033817503252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783)⟩,⟨powerIntervalFromScaled (279089988261490717/200000000000000000:ℚ) (16259116789731,16270573520566), powerIntervalFromScaled (1144740349002287/781250000000000:ℚ) (17459252982403,17473358573162)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (17840120261/10278988800:ℚ) (33082690730946,33265595234430), powerIntervalFromScaled (716387327999/411159552000:ℚ) (33363253761327,33549015003541)⟩,⟨powerIntervalFromScaled (1182446223945904927/1000000000000000000:ℚ) (12769307971580,12773832404453), powerIntervalFromScaled (1247525026820264937/1000000000000000000:ℚ) (13807293718166,13813750314010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31029896148456,31192241946032)⟩,⟨powerIntervalFromScaled (950188165583704927/1000000000000000000:ℚ) (9280761969338,9281764439253), powerIntervalFromScaled (1011847721069364937/1000000000000000000:ℚ) (10173293183477,10173546477812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865)⟩,⟨powerIntervalFromScaled (1408488335870004927/1000000000000000000:ℚ) (16481194808540,16493132266778), powerIntervalFromScaled (1478880846852664937/1000000000000000000:ℚ) (17696369850844,17711013235357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (716387327999/411159552000:ℚ) (33363253761327,33549015003541), powerIntervalFromScaled (359584922779/205579776000:ℚ) (33645094683128,33833736734419)⟩,⟨powerIntervalFromScaled (596257772120893219/500000000000000000:ℚ) (12928236863957,12933049431888), powerIntervalFromScaled (1258112013576037711/1000000000000000000:ℚ) (13978549602692,13985336108700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31029896148456,31192241946032), powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067)⟩,⟨powerIntervalFromScaled (479589891477343219/500000000000000000:ℚ) (9409336714375,9410165716771), powerIntervalFromScaled (1021336128540837711/1000000000000000000:ℚ) (10312750673415,10313210920653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865), powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383)⟩,⟨powerIntervalFromScaled (710749770630743219/500000000000000000:ℚ) (16703751807182,16716175389713), powerIntervalFromScaled (1492467829572437711/1000000000000000000:ℚ) (17934030522637,17949217564943)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (359584922779/205579776000:ℚ) (33645094683128,33833736734419), powerIntervalFromScaled (721952363117/411159552000:ℚ) (33928214338782,34119761335870)⟩,⟨powerIntervalFromScaled (601269662481970109/500000000000000000:ℚ) (13087059586319,13092162930479), powerIntervalFromScaled (1268654015810450761/1000000000000000000:ℚ) (14149735948341,14156855275141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152)⟩,⟨powerIntervalFromScaled (484062568480520109/500000000000000000:ℚ) (9537802280479,9538455426897), powerIntervalFromScaled (1030778773338650761/1000000000000000000:ℚ) (10452126842162,10452796656294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183)⟩,⟨powerIntervalFromScaled (717241707486820109/500000000000000000:ℚ) (16926774774944,16939689819780), powerIntervalFromScaled (1506028440641750761/1000000000000000000:ℚ) (18172221575630,18187958078937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (721952363117/411159552000:ℚ) (33928214338782,34119761335870), powerIntervalFromScaled (181183720169/102789888000:ℚ) (34212613568018,34407089713822)⟩,⟨powerIntervalFromScaled (1212517409647529311/1000000000000000000:ℚ) (13245762570503,13251159266887), powerIntervalFromScaled (639575432129262467/500000000000000000:ℚ) (14320838642902,14328293632853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227)⟩,⟨powerIntervalFromScaled (977024073502229311/1000000000000000000:ℚ) (9666145163163,9666620124635), powerIntervalFromScaled (520087744349512467/500000000000000000:ℚ) (10591407726924,10592289659383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592)⟩,⟨powerIntervalFromScaled (1447439815809529311/1000000000000000000:ℚ) (17150250818734,17163662605134), powerIntervalFromScaled (759781263617762467/500000000000000000:ℚ) (18410929704284,18427221411081)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (181183720169/102789888000:ℚ) (34212613568018,34407089713822), powerIntervalFromScaled (145503479647/82231910400:ℚ) (34498293207887,34695722771343)⟩,⟨powerIntervalFromScaled (1222449643175777449/1000000000000000000:ℚ) (13404332379650,13410024939349), powerIntervalFromScaled (1289602391109757823/1000000000000000000:ℚ) (14491843704696,14499637132140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195)⟩,⟨powerIntervalFromScaled (985876439808777449/1000000000000000000:ℚ) (9794352006907,9794646513686), powerIntervalFromScaled (1049526109294957823/1000000000000000000:ℚ) (10730579511864,10731676051781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446)⟩,⟨powerIntervalFromScaled (1460368603860677449/1000000000000000000:ℚ) (17374167160726,17388080909319), powerIntervalFromScaled (1533069937920057823/1000000000000000000:ℚ) (18650141717389,18666994309544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (145503479647/82231910400:ℚ) (34498293207887,34695722771343), powerIntervalFromScaled (365149957897/205579776000:ℚ) (34785254092773,34985661408662)⟩,⟨powerIntervalFromScaled (77020991984972761/62500000000000000:ℚ) (13562755705988,13568746575459), powerIntervalFromScaled (650004214992650909/500000000000000000:ℚ) (14662737280396,14670871851915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947)⟩,⟨powerIntervalFromScaled (62167630276366511/62500000000000000:ℚ) (9922409602277,9922521443564), powerIntervalFromScaled (529415235606900909/500000000000000000:ℚ) (10869628525318,10870942099778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118)⟩,⟨powerIntervalFromScaled (92079352530435261/62500000000000000:ℚ) (17598511136114,17612932009021), powerIntervalFromScaled (773275261315450909/500000000000000000:ℚ) (18889844535866,18907263634739)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (365149957897/205579776000:ℚ) (34785254092773,34985661408662), powerIntervalFromScaled (733082433353/411159552000:ℚ) (35073497054419,35276906523190)⟩,⟨powerIntervalFromScaled (62108797145730891/50000000000000000:ℚ) (13721019368649,13727310929989), powerIntervalFromScaled (262073763182848001/200000000000000000:ℚ) (14833505642910,14841983997585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32675326091553,32854102483381)⟩,⟨powerIntervalFromScaled (50172042858565891/50000000000000000:ℚ) (10050231906793,10050304883118), powerIntervalFromScaled (213617682386668001/200000000000000000:ℚ) (11008541237080,11010074211381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118), powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536)⟩,⟨powerIntervalFromScaled (74307139414725891/50000000000000000:ℚ) (17823270190902,17838203291865), powerIntervalFromScaled (312000826529768001/200000000000000000:ℚ) (19130025190603,19148016357152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (733082433353/411159552000:ℚ) (35073497054419,35276906523190), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35363022921940,35569459009540)⟩,⟨powerIntervalFromScaled (625984852720837231/500000000000000000:ℚ) (13879110311587,13885704882805), powerIntervalFromScaled (660341692655614031/500000000000000000:ℚ) (15004135189337,15012959899007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32675326091553,32854102483381), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (506076304577537231/500000000000000000:ℚ) (10177765036220,10178024923865), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (749493955557937231/500000000000000000:ℚ) (18048431879791,18063882254297), powerIntervalFromScaled (786715310289364031/500000000000000000:ℚ) (19370670820403,19389239555293)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T7Pack4Fast.wy smallRowParametersB7T7Pack4Fast.wz smallRowParametersB7T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T8Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5920804273129/8000000000000:ℚ),(5070868273129/8000000000000:ℚ),(3479/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (371798021/2141456000:ℚ) (219949744546,223834735446)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527391294123858421/1000000000000000000:ℚ) (3927205502527,3932520632067)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679), powerIntervalFromScaled (2978362567/12848736000:ℚ) (413005092499,419087044194)⟩,⟨powerIntervalFromScaled (30108224910497453/62500000000000000:ℚ) (3440585740233,3445901842136), powerIntervalFromScaled (713726311092955381/1000000000000000000:ℚ) (6109909786283,6114267239149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769), powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614)⟩,⟨powerIntervalFromScaled (27279968732872453/62500000000000000:ℚ) (2978849587830,2984074448809), powerIntervalFromScaled (687311206005955381/1000000000000000000:ℚ) (5782410507201,5786995716272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/2141456000:ℚ) (219949744546,223834735446), powerIntervalFromScaled (3714001811/12848736000:ℚ) (668251769742,676597362550)⟩,⟨powerIntervalFromScaled (28498785420772453/62500000000000000:ℚ) (3175256004883,3180531478502), powerIntervalFromScaled (700925165077155381/1000000000000000000:ℚ) (5950488202365,5954959781212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (413005092499,419087044194), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (620282361420418643/1000000000000000000:ℚ) (4977468548231,4982496118026), powerIntervalFromScaled (33501426211141299/40000000000000000:ℚ) (7718287589443,7721180759009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614), powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294)⟩,⟨powerIntervalFromScaled (558294222803118643/1000000000000000000:ℚ) (4267860347998,4273122127454), powerIntervalFromScaled (31705997161665299/40000000000000000:ℚ) (7121560520401,7125059588624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/12848736000:ℚ) (668251769742,676597362550), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (580733346755918643/1000000000000000000:ℚ) (4520747979329,4525944516112), powerIntervalFromScaled (32480439502169299/40000000000000000:ℚ) (7377094805530,7380342923693)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059)⟩,⟨powerIntervalFromScaled (368237801406370029/500000000000000000:ℚ) (6396479627990,6400616909864), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082)⟩,⟨powerIntervalFromScaled (333499430755220029/500000000000000000:ℚ) (5534479054987,5539218920239), powerIntervalFromScaled (6096273585574809/7812500000000000:ℚ) (6960353441918,6964004035345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (698684981/1511616000:ℚ) (1859306733537,1873711157141)⟩,⟨powerIntervalFromScaled (344867066752270029/500000000000000000:ℚ) (5812212673801,5816778244380), powerIntervalFromScaled (12541722822358993/15625000000000000:ℚ) (7253457754671,7256828917616)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059), powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192)⟩,⟨powerIntervalFromScaled (776854635078736277/1000000000000000000:ℚ) (6915205475290,6918897542922), powerIntervalFromScaled (830070209555225311/1000000000000000000:ℚ) (7617992745889,7620992560566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028)⟩,⟨powerIntervalFromScaled (703880488895136277/1000000000000000000:ℚ) (5987174758260,5991620615279), powerIntervalFromScaled (760833102019225311/1000000000000000000:ℚ) (6707860984201,6711738008244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698684981/1511616000:ℚ) (1859306733537,1873711157141), powerIntervalFromScaled (25238503039/51394944000:ℚ) (2121740005681,2136882946591)⟩,⟨powerIntervalFromScaled (726453845038836277/1000000000000000000:ℚ) (6269726439434,6273963445718), powerIntervalFromScaled (783503654590925311/1000000000000000000:ℚ) (7001837163996,7005449275999)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479)⟩,⟨powerIntervalFromScaled (195055605227706503/250000000000000000:ℚ) (6959042652179,6962694455715), powerIntervalFromScaled (416422147588114671/500000000000000000:ℚ) (7655212989664,7658173448863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028), powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321)⟩,⟨powerIntervalFromScaled (175980965706656503/250000000000000000:ℚ) (5987713719448,5992159196161), powerIntervalFromScaled (380038915098464671/500000000000000000:ℚ) (6698135794101,6702021267953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25238503039/51394944000:ℚ) (2121740005681,2136882946591), powerIntervalFromScaled (2226809727/4282912000:ℚ) (2403022458149,2418791256636)⟩,⟨powerIntervalFromScaled (181530804148781503/250000000000000000:ℚ) (6265558371806,6269798594844), powerIntervalFromScaled (391299903333114671/500000000000000000:ℚ) (6990040739394,6993663830326)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926)⟩,⟨powerIntervalFromScaled (1548326692274649/1953125000000000:ℚ) (7122785590016,7126283486395), powerIntervalFromScaled (410106384401929009/500000000000000000:ℚ) (7486198363792,7489335411350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2769785978298,2786145537537)⟩,⟨powerIntervalFromScaled (22339036193235009/31250000000000000:ℚ) (6123956689585,6128303795960), powerIntervalFromScaled (372043958869329009/500000000000000000:ℚ) (6493291832206,6497350495857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/4282912000:ℚ) (2403022458149,2418791256636), powerIntervalFromScaled (54926647133/102789888000:ℚ) (2550793363365,2566829083382)⟩,⟨powerIntervalFromScaled (2878050014058673/3906250000000000:ℚ) (6400352287338,6404486464812), powerIntervalFromScaled (383124365342929009/500000000000000000:ℚ) (6777725049915,6781540774551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438)⟩,⟨powerIntervalFromScaled (49448611442857029/62500000000000000:ℚ) (7102247144631,7105764646830), powerIntervalFromScaled (204624632949167929/250000000000000000:ℚ) (7463353113027,7466513609103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2769785978298,2786145537537), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962)⟩,⟨powerIntervalFromScaled (44483341064582029/62500000000000000:ℚ) (6085004102096,6089379784808), powerIntervalFromScaled (185190122912492929/250000000000000000:ℚ) (6450917727189,6455011060230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54926647133/102789888000:ℚ) (2550793363365,2566829083382), powerIntervalFromScaled (28204930409/51394944000:ℚ) (2703348929357,2719618950174)⟩,⟨powerIntervalFromScaled (45833937057007029/62500000000000000:ℚ) (6356773062263,6360941977770), powerIntervalFromScaled (190664938285817929/250000000000000000:ℚ) (6731400085050,6735256572631)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798)⟩,⟨powerIntervalFromScaled (387105228084870643/500000000000000000:ℚ) (6880848513670,6884571857196), powerIntervalFromScaled (825755396791979289/1000000000000000000:ℚ) (7560214248240,7563274634789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453)⟩,⟨powerIntervalFromScaled (345902113952120643/500000000000000000:ℚ) (5837713222456,5842261813663), powerIntervalFromScaled (746449119346679289/1000000000000000000:ℚ) (6523414297658,6527448072608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28204930409/51394944000:ℚ) (2703348929357,2719618950174), powerIntervalFromScaled (14844072047/25697472000:ℚ) (3022905574356,3039540643275)⟩,⟨powerIntervalFromScaled (356302316761020643/500000000000000000:ℚ) (6095887677971,6100255412489), powerIntervalFromScaled (768032214903579289/1000000000000000000:ℚ) (6800782736477,6804578001029)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913)⟩,⟨powerIntervalFromScaled (764860477873178597/1000000000000000000:ℚ) (6759794200052,6763625757140), powerIntervalFromScaled (815927213877464339/1000000000000000000:ℚ) (7429127066653,7432322503304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3559503938344,3576410195019)⟩,⟨powerIntervalFromScaled (679681062562578597/1000000000000000000:ℚ) (5688875717498,5693521114538), powerIntervalFromScaled (733622007778064339/1000000000000000000:ℚ) (6360306476061,6364472591053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14844072047/25697472000:ℚ) (3022905574356,3039540643275), powerIntervalFromScaled (10390452593/17131648000:ℚ) (3361870680061,3378723483484)⟩,⟨powerIntervalFromScaled (699449733716078597/1000000000000000000:ℚ) (5932199254866,5936683534491), powerIntervalFromScaled (754407109792664339/1000000000000000000:ℚ) (6625259644199,6629207785344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815)⟩,⟨powerIntervalFromScaled (751306744074124383/1000000000000000000:ℚ) (6585522391385,6589504215718), powerIntervalFromScaled (400970044843985033/500000000000000000:ℚ) (7243820775189,7247201401627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3559503938344,3576410195019), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658)⟩,⟨powerIntervalFromScaled (663547380489824383/1000000000000000000:ℚ) (5492692355864,5497456724562), powerIntervalFromScaled (358411799806735033/500000000000000000:ℚ) (6148681766463,6153010548042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10390452593/17131648000:ℚ) (3361870680061,3378723483484), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034)⟩,⟨powerIntervalFromScaled (682058603452224383/1000000000000000000:ℚ) (5717969385505,5722596297884), powerIntervalFromScaled (368293462720885033/500000000000000000:ℚ) (6397892102972,6402028252971)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553)⟩,⟨powerIntervalFromScaled (155002408277148149/250000000000000000:ℚ) (4974271826440,4979300796347), powerIntervalFromScaled (812750704613015971/1000000000000000000:ℚ) (7386914088050,7390152304906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5465467342083,5480634599183)⟩,⟨powerIntervalFromScaled (130985983661398149/250000000000000000:ℚ) (3889761574546,3895080024551), powerIntervalFromScaled (725015379848215971/1000000000000000000:ℚ) (6251598802748,6255849770028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034), powerIntervalFromScaled (9646856551/12848736000:ℚ) (5353593649766,5368959772666)⟩,⟨powerIntervalFromScaled (133777854324323149/250000000000000000:ℚ) (4011467736743,4016773512275), powerIntervalFromScaled (743529832354315971/1000000000000000000:ℚ) (6486178619810,6490243131303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (338671616031012769/500000000000000000:ℚ) (5660313673615,5664977008246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5465467342083,5480634599183), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (383043137958770289/1000000000000000000:ℚ) (2461477833879,2466476037792), powerIntervalFromScaled (290571632895962769/500000000000000000:ℚ) (4525410295987,4530605434190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/12848736000:ℚ) (5353593649766,5368959772666), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (383043137958770289/1000000000000000000:ℚ) (2461477833879,2466476037792), powerIntervalFromScaled (296165317511812769/500000000000000000:ℚ) (4653235876332,4658389987437)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (374159615570329971/500000000000000000:ℚ) (6547302989489,6551316883364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323525955616179971/500000000000000000:ℚ) (5294370096471,5299244430265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (728237061483/1000000000000:ℚ) (6292221626636,6296441202906)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569)⟩,⟨powerIntervalFromScaled (147518178328718643/1000000000000000000:ℚ) (610695967895,613171593906), powerIntervalFromScaled (26449617807413299/40000000000000000:ℚ) (5464818309408,5469598767852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631)⟩,⟨powerIntervalFromScaled (230823012152118643/1000000000000000000:ℚ) (1174517079125,1178162780195), powerIntervalFromScaled (29227086327661299/40000000000000000:ℚ) (6323044474789,6327239979755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (1090949333/755808000:ℚ) (22175990131469,22257529139858)⟩,⟨powerIntervalFromScaled (316303180143318643/1000000000000000000:ℚ) (1860957841229,1865491454943), powerIntervalFromScaled (33968363140569299/40000000000000000:ℚ) (7875941388726,7878663123660)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667)⟩,⟨powerIntervalFromScaled (40333403994599933/100000000000000000:ℚ) (2654260972423,2659360446670), powerIntervalFromScaled (694854625398455381/1000000000000000000:ℚ) (5875353790479,5879877024800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713)⟩,⟨powerIntervalFromScaled (47222157983939933/100000000000000000:ℚ) (3341816644416,3347121209950), powerIntervalFromScaled (755462020003055381/1000000000000000000:ℚ) (6638797566734,6642734153691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090949333/755808000:ℚ) (22175990131469,22257529139858), powerIntervalFromScaled (38575491007/25697472000:ℚ) (24145360984839,24243644849520)⟩,⟨powerIntervalFromScaled (58979215555199933/100000000000000000:ℚ) (4624133083655,4629296987324), powerIntervalFromScaled (891904624483755381/1000000000000000000:ℚ) (8461038601679,8463084910077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974)⟩,⟨powerIntervalFromScaled (30463001742172453/62500000000000000:ℚ) (3499970783048,3505291838206), powerIntervalFromScaled (200015882722178077/250000000000000000:ℚ) (7219072031711,7222476876385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835)⟩,⟨powerIntervalFromScaled (34219530195041203/62500000000000000:ℚ) (4147995501735,4153280707863), powerIntervalFromScaled (212689873043703077/250000000000000000:ℚ) (7896955816029,7899654353069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38575491007/25697472000:ℚ) (24145360984839,24243644849520), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575)⟩,⟨powerIntervalFromScaled (42674775091953703/62500000000000000:ℚ) (5727007240281,5731628366828), powerIntervalFromScaled (251564804362203077/250000000000000000:ℚ) (10091435109772,10091568217716)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25180573788751,25287963198791)⟩,⟨powerIntervalFromScaled (628467255951292673/1000000000000000000:ℚ) (5073706647721,5078690684978), powerIntervalFromScaled (798791868361958421/1000000000000000000:ℚ) (7202316077105,7205737248950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447)⟩,⟨powerIntervalFromScaled (678723540391192673/1000000000000000000:ℚ) (5677171871161,5681824643611), powerIntervalFromScaled (844122611927558421/1000000000000000000:ℚ) (7807123215785,7809920350873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575), powerIntervalFromScaled (81600623069/51394944000:ℚ) (27269525338762,27395883412234)⟩,⟨powerIntervalFromScaled (832845613445992673/1000000000000000000:ℚ) (7655230690649,7658191131069), powerIntervalFromScaled (1009583889706258421/1000000000000000000:ℚ) (10140108468114,10140312924045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25180573788751,25287963198791), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627)⟩,⟨powerIntervalFromScaled (134347112381655993/200000000000000000:ℚ) (5591988112357,5596693509288), powerIntervalFromScaled (847842652588372461/1000000000000000000:ℚ) (7857435396402,7860177493055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596)⟩,⟨powerIntervalFromScaled (143332981740435993/200000000000000000:ℚ) (6146693387548,6151023648123), powerIntervalFromScaled (887533261885272461/1000000000000000000:ℚ) (8400528140531,8402647083934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81600623069/51394944000:ℚ) (27269525338762,27395883412234), powerIntervalFromScaled (41541918377/25697472000:ℚ) (28356566110879,28493093255170)⟩,⟨powerIntervalFromScaled (176126143381875993/200000000000000000:ℚ) (8305259342660,8307491365484), powerIntervalFromScaled (1063246350742672461/1000000000000000000:ℚ) (10935818318644,10937236114418)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383)⟩,⟨powerIntervalFromScaled (714578061207588219/1000000000000000000:ℚ) (6120564313848,6124913923208), powerIntervalFromScaled (179300900125001847/200000000000000000:ℚ) (8524859987446,8526829008856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667)⟩,⟨powerIntervalFromScaled (753910122939588219/1000000000000000000:ℚ) (6618884711214,6622838279317), powerIntervalFromScaled (186055731710681847/200000000000000000:ℚ) (8998062996060,8999437768039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41541918377/25697472000:ℚ) (28356566110879,28493093255170), powerIntervalFromScaled (28189016813/17131648000:ℚ) (29466551032632,29613661910474)⟩,⟨powerIntervalFromScaled (928004251370588219/1000000000000000000:ℚ) (8965944227287,8967360493688), powerIntervalFromScaled (223306997706821847/200000000000000000:ℚ) (11744434890825,11747171840517)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27827679492707,27959234316209)⟩,⟨powerIntervalFromScaled (31573946419281123/40000000000000000:ℚ) (7078273584211,7081813862737), powerIntervalFromScaled (889595095370480667/1000000000000000000:ℚ) (8429051940287,8431136722759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690)⟩,⟨powerIntervalFromScaled (32912471577529123/40000000000000000:ℚ) (7520876907472,7523978168243), powerIntervalFromScaled (920306978618580667/1000000000000000000:ℚ) (8857513985229,8859069101549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28189016813/17131648000:ℚ) (29466551032632,29613661910474), powerIntervalFromScaled (170617314563/102789888000:ℚ) (30030169190445,30182729122233)⟩,⟨powerIntervalFromScaled (40292796331937123/40000000000000000:ℚ) (10106955672856,10107111494742), powerIntervalFromScaled (1111944575972880667/1000000000000000000:ℚ) (11674067392156,11676686253083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27827679492707,27959234316209), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297)⟩,⟨powerIntervalFromScaled (811068703198933433/1000000000000000000:ℚ) (7364592537477,7367853234998), powerIntervalFromScaled (456494070867114189/500000000000000000:ℚ) (8754801543187,8756486418610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788)⟩,⟨powerIntervalFromScaled (841495098661033433/1000000000000000000:ℚ) (7771648561124,7774484221755), powerIntervalFromScaled (470284079141664189/500000000000000000:ℚ) (9143821191700,9145005584463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170617314563/102789888000:ℚ) (30030169190445,30182729122233), powerIntervalFromScaled (21512566031/12848736000:ℚ) (30599549228565,30757663898150)⟩,⟨powerIntervalFromScaled (1031317672972733433/1000000000000000000:ℚ) (10460098888020,10460780770869), powerIntervalFromScaled (568830155359764189/500000000000000000:ℚ) (12069977589815,12073268764375)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28926552901299,29068490122615)⟩,⟨powerIntervalFromScaled (416339100011109271/500000000000000000:ℚ) (7652982860611,7655945685256), powerIntervalFromScaled (29258625980129109/31250000000000000:ℚ) (9082930307882,9084194643554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167)⟩,⟨powerIntervalFromScaled (429999737079609271/500000000000000000:ℚ) (8022560812554,8025119015784), powerIntervalFromScaled (30020450678729109/31250000000000000:ℚ) (9430476371672,9431276609385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21512566031/12848736000:ℚ) (30599549228565,30757663898150), powerIntervalFromScaled (3403602783/2015488000:ℚ) (31174699631700,31338475387207)⟩,⟨powerIntervalFromScaled (527604159930709271/500000000000000000:ℚ) (10815430383782,10816659054248), powerIntervalFromScaled (36352329931979109/31250000000000000:ℚ) (12468427743375,12472414580245)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28926552901299,29068490122615), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487)⟩,⟨powerIntervalFromScaled (106771995648939859/125000000000000000:ℚ) (7943325251087,7945972315105), powerIntervalFromScaled (479728729996833289/500000000000000000:ℚ) (9413316204747,9414139797498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316)⟩,⟨powerIntervalFromScaled (109790446845964859/125000000000000000:ℚ) (8273492731952,8275762109942), powerIntervalFromScaled (490282149388283289/500000000000000000:ℚ) (9717353501271,9717756678496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3403602783/2015488000:ℚ) (31174699631700,31338475387207), powerIntervalFromScaled (87533477809/51394944000:ℚ) (31755628824080,31925172673958)⟩,⟨powerIntervalFromScaled (134873829778952359/125000000000000000:ℚ) (11172835375969,11174631119329), powerIntervalFromScaled (594392993420383289/500000000000000000:ℚ) (12869299411169,12874004793858)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30048406261026,30201143335697)⟩,⟨powerIntervalFromScaled (875560836273339121/1000000000000000000:ℚ) (8235503666944,8237817485715), powerIntervalFromScaled (30704098411037339/31250000000000000:ℚ) (9745840282316,9746203357619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803)⟩,⟨powerIntervalFromScaled (896466084144239121/1000000000000000000:ℚ) (8524326348401,8526296018912), powerIntervalFromScaled (31259260833243589/31250000000000000:ℚ) (10004323148809,10004329415056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87533477809/51394944000:ℚ) (31755628824080,31925172673958), powerIntervalFromScaled (176550169303/102789888000:ℚ) (32342345170400,32517764779526)⟩,⟨powerIntervalFromScaled (1102663441075039121/1000000000000000000:ℚ) (11532201726432,11534584388103), powerIntervalFromScaled (9485885105750741/7812500000000000:ℚ) (13272476707800,13277923055907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30048406261026,30201143335697), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560)⟩,⟨powerIntervalFromScaled (179366334666450717/200000000000000000:ℚ) (8529405134007,8531368624893), powerIntervalFromScaled (31421745163888637/31250000000000000:ℚ) (10080269705647,10080386494733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047)⟩,⟨powerIntervalFromScaled (182885141982310717/200000000000000000:ℚ) (8774946513840,8776606076287), powerIntervalFromScaled (3983785738254439/3906250000000000:ℚ) (10290856106431,10291283680379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176550169303/102789888000:ℚ) (32342345170400,32517764779526), powerIntervalFromScaled (14836115249/8565824000:ℚ) (32934856976736,33116260662575)⟩,⟨powerIntervalFromScaled (225245112853930717/200000000000000000:ℚ) (11893419809475,11896408796628), powerIntervalFromScaled (1210444530220641/976562500000000:ℚ) (13677846180149,13684055450726)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970)⟩,⟨powerIntervalFromScaled (458993679071943219/500000000000000000:ℚ) (8824919570585,8826516051622), powerIntervalFromScaled (1028350318663164937/1000000000000000000:ℚ) (10416225970141,10416841544129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047), powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067)⟩,⟨powerIntervalFromScaled (466100591420743219/500000000000000000:ℚ) (9025240778034,9026580309442), powerIntervalFromScaled (1039221314872864937/1000000000000000000:ℚ) (10577238250624,10578098481575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14836115249/8565824000:ℚ) (32934856976736,33116260662575), powerIntervalFromScaled (179516596673/102789888000:ℚ) (33533172491449,33720669220263)⟩,⟨powerIntervalFromScaled (574837932891343219/500000000000000000:ℚ) (12256382388842,12259996672101), powerIntervalFromScaled (1264690448492464937/1000000000000000000:ℚ) (14085296692889,14092290381877)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31483142938209,31649975038398)⟩,⟨powerIntervalFromScaled (478680337164370109/500000000000000000:ℚ) (9383279543085,9384143906960), powerIntervalFromScaled (1021675386063250761/1000000000000000000:ℚ) (10317748014813,10318215729051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152)⟩,⟨powerIntervalFromScaled (484062568480520109/500000000000000000:ℚ) (9537802280479,9538455426897), powerIntervalFromScaled (1030778773338650761/1000000000000000000:ℚ) (10452126842162,10452796656294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179516596673/102789888000:ℚ) (33533172491449,33720669220263), powerIntervalFromScaled (120172135677/68526592000:ℚ) (33834509201493,34025093515870)⟩,⟨powerIntervalFromScaled (595673552898020109/500000000000000000:ℚ) (12909763155288,12914542084378), powerIntervalFromScaled (1259187233810450761/1000000000000000000:ℚ) (13995979545609,14002799800380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31483142938209,31649975038398), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423)⟩,⟨powerIntervalFromScaled (968010269590229311/1000000000000000000:ℚ) (9536149172758,9536804598062), powerIntervalFromScaled (516428686809312467/500000000000000000:ℚ) (10482886504084,10483602933244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227)⟩,⟨powerIntervalFromScaled (977024073502229311/1000000000000000000:ℚ) (9666145163163,9666620124635), powerIntervalFromScaled (520087744349512467/500000000000000000:ℚ) (10591407726924,10592289659383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120172135677/68526592000:ℚ) (33834509201493,34025093515870), powerIntervalFromScaled (90499905179/51394944000:ℚ) (34137299906056,34330999289174)⟩,⟨powerIntervalFromScaled (1203146895918629311/1000000000000000000:ℚ) (13096705885813,13101826981121), powerIntervalFromScaled (635770910896862467/500000000000000000:ℚ) (14196743795295,14203955042636)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32067150943476,32239808354458)⟩,⟨powerIntervalFromScaled (978630637634977449/1000000000000000000:ℚ) (9689373071836,9689815520701), powerIntervalFromScaled (1044010949421257823/1000000000000000000:ℚ) (10648424433534,10649393968644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195)⟩,⟨powerIntervalFromScaled (985876439808777449/1000000000000000000:ℚ) (9794352006907,9794646513686), powerIntervalFromScaled (1049526109294957823/1000000000000000000:ℚ) (10730579511864,10731676051781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90499905179/51394944000:ℚ) (34137299906056,34330999289174), powerIntervalFromScaled (363482834401/205579776000:ℚ) (34441545620338,34638387635430)⟩,⟨powerIntervalFromScaled (1214918276979577449/1000000000000000000:ℚ) (13284038424464,13289506285748), powerIntervalFromScaled (1283868877518457823/1000000000000000000:ℚ) (14397954459849,14405561705383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32067150943476,32239808354458), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016)⟩,⟨powerIntervalFromScaled (61826352832404011/62500000000000000:ℚ) (9842938410780,9843163895470), powerIntervalFromScaled (527567984610350909/500000000000000000:ℚ) (10814348671458,10815575651376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947)⟩,⟨powerIntervalFromScaled (62167630276366511/62500000000000000:ℚ) (9922409602277,9922521443564), powerIntervalFromScaled (529415235606900909/500000000000000000:ℚ) (10869628525318,10870942099778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363482834401/205579776000:ℚ) (34441545620338,34638387635430), powerIntervalFromScaled (60827674681/34263296000:ℚ) (34747247356091,34947259646222)⟩,⟨powerIntervalFromScaled (76666319562791511/62500000000000000:ℚ) (13471748125700,13477567298255), powerIntervalFromScaled (648084126870650909/500000000000000000:ℚ) (14599598502701,14607606695580)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32656950530310,32835541264737)⟩,⟨powerIntervalFromScaled (49989158035075891/50000000000000000:ℚ) (9996832505845,9996837088653), powerIntervalFromScaled (213246458013788001/200000000000000000:ℚ) (10980646228814,10982134940326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32675326091553,32854102483381)⟩,⟨powerIntervalFromScaled (50172042858565891/50000000000000000:ℚ) (10050231906793,10050304883118), powerIntervalFromScaled (213617682386668001/200000000000000000:ℚ) (11008541237080,11010074211381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60827674681/34263296000:ℚ) (34747247356091,34947259646222), powerIntervalFromScaled (366449261771/205579776000:ℚ) (35054406121646,35257616409486)⟩,⟨powerIntervalFromScaled (61918763462320891/50000000000000000:ℚ) (13659822468511,13665997443286), powerIntervalFromScaled (261687960908768001/200000000000000000:ℚ) (14801663010260,14810077043270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32656950530310,32835541264737), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (505157526515387231/500000000000000000:ℚ) (10150822608626,10151042815501), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32675326091553,32854102483381), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (506076304577537231/500000000000000000:ℚ) (10177765036220,10178024923865), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366449261771/205579776000:ℚ) (35054406121646,35257616409486), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35363022921940,35569459009540)⟩,⟨powerIntervalFromScaled (625030306082187231/500000000000000000:ℚ) (13848249053747,13854784267468), powerIntervalFromScaled (660341692655614031/500000000000000000:ℚ) (15004135189337,15012959899007)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T8Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T8Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (3518156803/12848736000:ℚ) (593815368800,601557139763)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (523416641681558421/1000000000000000000:ℚ) (3884044301524,3889363212756)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831), powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571)⟩,⟨powerIntervalFromScaled (23318269264391203/62500000000000000:ℚ) (2368626676355,2373568404604), powerIntervalFromScaled (641342025051355381/1000000000000000000:ℚ) (5226259168097,5231168809077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769), powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614)⟩,⟨powerIntervalFromScaled (27279968732872453/62500000000000000:ℚ) (2978849587830,2984074448809), powerIntervalFromScaled (687311206005955381/1000000000000000000:ℚ) (5782410507201,5786995716272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/12848736000:ℚ) (593815368800,601557139763), powerIntervalFromScaled (1963766233/5139494400:ℚ) (1227804645077,1239674243909)⟩,⟨powerIntervalFromScaled (24979554912278703/62500000000000000:ℚ) (2619138396457,2624220975713), powerIntervalFromScaled (663538602651755381/1000000000000000000:ℚ) (5492586210970,5497350641327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (480070865045818643/1000000000000000000:ℚ) (3423272378477,3428586758143), powerIntervalFromScaled (29183843575889299/40000000000000000:ℚ) (6309382752721,6313588953768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614), powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294)⟩,⟨powerIntervalFromScaled (558294222803118643/1000000000000000000:ℚ) (4267860347998,4273122127454), powerIntervalFromScaled (31705997161665299/40000000000000000:ℚ) (7121560520401,7125059588624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/5139494400:ℚ) (1227804645077,1239674243909), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119)⟩,⟨powerIntervalFromScaled (507982239420618643/1000000000000000000:ℚ) (3717875604513,3723202525828), powerIntervalFromScaled (30242228000829299/40000000000000000:ℚ) (6646420241154,6650350304830)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481)⟩,⟨powerIntervalFromScaled (304983555985270029/500000000000000000:ℚ) (4857013220489,4862091478307), powerIntervalFromScaled (672129643115737229/1000000000000000000:ℚ) (5596781161129,5601483646588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294), powerIntervalFromScaled (927505853/2015488000:ℚ) (1841626026272,1855974818305)⟩,⟨powerIntervalFromScaled (345753883694070029/500000000000000000:ℚ) (5834059100435,5838610134619), powerIntervalFromScaled (750133805740337229/1000000000000000000:ℚ) (6570508566221,6574503026863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119), powerIntervalFromScaled (10637582491/20557977600:ℚ) (2378046619020,2393766245581)⟩,⟨powerIntervalFromScaled (318864312330270029/500000000000000000:ℚ) (5183300369678,5188231620366), powerIntervalFromScaled (699978603345937229/1000000000000000000:ℚ) (5938752901552,5943232639351)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382)⟩,⟨powerIntervalFromScaled (615055552666951899/1000000000000000000:ℚ) (4916316655153,4921370491310), powerIntervalFromScaled (21130252249058611/31250000000000000:ℚ) (5645973494894,5650645756947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1841626026272,1855974818305), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082)⟩,⟨powerIntervalFromScaled (699746280696951899/1000000000000000000:ℚ) (5935873724618,5940355459041), powerIntervalFromScaled (2959076422588967/3906250000000000:ℚ) (6665279020076,6669192890625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10637582491/20557977600:ℚ) (2378046619020,2393766245581), powerIntervalFromScaled (27985215007/51394944000:ℚ) (2657651228126,2673855318493)⟩,⟨powerIntervalFromScaled (642467136555851899/1000000000000000000:ℚ) (5239658149877,5244560946037), powerIntervalFromScaled (5499074257093559/7812500000000000:ℚ) (5987187382984,5991633231095)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162)⟩,⟨powerIntervalFromScaled (616211500181736277/1000000000000000000:ℚ) (4929820303297,4934868433453), powerIntervalFromScaled (676291929600525311/1000000000000000000:ℚ) (5647484356901,5652155680853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028)⟩,⟨powerIntervalFromScaled (703880488895136277/1000000000000000000:ℚ) (5987174758260,5991620615279), powerIntervalFromScaled (760833102019225311/1000000000000000000:ℚ) (6707860984201,6711738008244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27985215007/51394944000:ℚ) (2657651228126,2673855318493), powerIntervalFromScaled (58752947573/102789888000:ℚ) (2954151756259,2970721975075)⟩,⟨powerIntervalFromScaled (643069942190436277/1000000000000000000:ℚ) (5246841428824,5251740535018), powerIntervalFromScaled (703669205132025311/1000000000000000000:ℚ) (5984549581085,5988997289501)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880)⟩,⟨powerIntervalFromScaled (157237138917681503/250000000000000000:ℚ) (5079383851104,5084365237356), powerIntervalFromScaled (660150734841029533/1000000000000000000:ℚ) (5451667213960,5456455192290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2483694914328,2499614450628)⟩,⟨powerIntervalFromScaled (179510224298981503/250000000000000000:ℚ) (6163941110246,6168258510705), powerIntervalFromScaled (747707073585229533/1000000000000000000:ℚ) (6539480294527,6543500712645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58752947573/102789888000:ℚ) (2954151756259,2970721975075), powerIntervalFromScaled (24057682541/41115955200:ℚ) (3108784544484,3125490549592)⟩,⟨powerIntervalFromScaled (163863321824881503/250000000000000000:ℚ) (5395090966350,5399910770704), powerIntervalFromScaled (686987874996729533/1000000000000000000:ℚ) (5778437171128,5783024981720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271)⟩,⟨powerIntervalFromScaled (626481265388855743/1000000000000000000:ℚ) (5050301957782,5055296826870), powerIntervalFromScaled (328702883572464671/500000000000000000:ℚ) (5418584099313,5423390791658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2483694914328,2499614450628), powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321)⟩,⟨powerIntervalFromScaled (716952424283855743/1000000000000000000:ℚ) (6150296073992,6154623654134), powerIntervalFromScaled (373202157900764671/500000000000000000:ℚ) (6522842317909,6526876567334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24057682541/41115955200:ℚ) (3108784544484,3125490549592), powerIntervalFromScaled (15383866283/25697472000:ℚ) (3267696453101,3284505215056)⟩,⟨powerIntervalFromScaled (652580382210355743/1000000000000000000:ℚ) (5360581466968,5365420263323), powerIntervalFromScaled (341947676392964671/500000000000000000:ℚ) (5740477484550,5745089949479)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467)⟩,⟨powerIntervalFromScaled (19470131562203759/31250000000000000:ℚ) (5009877386158,5014890594072), powerIntervalFromScaled (326845733654029009/500000000000000000:ℚ) (5373919599488,5378751093298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2769785978298,2786145537537)⟩,⟨powerIntervalFromScaled (22339036193235009/31250000000000000:ℚ) (6123956689585,6128303795960), powerIntervalFromScaled (372043958869329009/500000000000000000:ℚ) (6493291832206,6497350495857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/25697472000:ℚ) (3267696453101,3284505215056), powerIntervalFromScaled (125853447823/205579776000:ℚ) (3430905133996,3447782512131)⟩,⟨powerIntervalFromScaled (20271420647628759/31250000000000000:ℚ) (5313907166873,5318771138473), powerIntervalFromScaled (339890665595329009/500000000000000000:ℚ) (5690101746205,5694746368622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256)⟩,⟨powerIntervalFromScaled (38665014075244529/62500000000000000:ℚ) (4958230426264,4963266377138), powerIntervalFromScaled (162252742711717929/250000000000000000:ℚ) (5317802943367,5322664836266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2769785978298,2786145537537), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962)⟩,⟨powerIntervalFromScaled (44483341064582029/62500000000000000:ℚ) (6085004102096,6089379784808), powerIntervalFromScaled (185190122912492929/250000000000000000:ℚ) (6450917727189,6455011060230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125853447823/205579776000:ℚ) (3430905133996,3447782512131), powerIntervalFromScaled (64317982691/102789888000:ℚ) (3598427914725,3615338673899)⟩,⟨powerIntervalFromScaled (40235688783725779/62500000000000000:ℚ) (5255199669482,5260094464245), powerIntervalFromScaled (168662144020042929/250000000000000000:ℚ) (5627448495187,5632132211913)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256), powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300)⟩,⟨powerIntervalFromScaled (298136392959770643/500000000000000000:ℚ) (4698545277857,4703683619710), powerIntervalFromScaled (653391867025479289/1000000000000000000:ℚ) (5370321988292,5375155456493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453)⟩,⟨powerIntervalFromScaled (345902113952120643/500000000000000000:ℚ) (5837713222456,5842261813663), powerIntervalFromScaled (746449119346679289/1000000000000000000:ℚ) (6523414297658,6527448072608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64317982691/102789888000:ℚ) (3598427914725,3615338673899), powerIntervalFromScaled (15788353/24185856:ℚ) (3946483541105,3963351059189)⟩,⟨powerIntervalFromScaled (310111795965320643/500000000000000000:ℚ) (4976779640498,4981807512274), powerIntervalFromScaled (678524316366779289/1000000000000000000:ℚ) (5674737700677,5679392002687)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322)⟩,⟨powerIntervalFromScaled (581898823432278597/1000000000000000000:ℚ) (4534007790981,4539200331931), powerIntervalFromScaled (638087264938364339/1000000000000000000:ℚ) (5187559150821,5192488282126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3559503938344,3576410195019)⟩,⟨powerIntervalFromScaled (679681062562578597/1000000000000000000:ℚ) (5688875717498,5693521114538), powerIntervalFromScaled (733622007778064339/1000000000000000000:ℚ) (6360306476061,6364472591053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/24185856:ℚ) (3946483541105,3963351059189), powerIntervalFromScaled (69883017809/102789888000:ℚ) (4311995938678,4328666534421)⟩,⟨powerIntervalFromScaled (604455428622378597/1000000000000000000:ℚ) (4793033841886,4798137272053), powerIntervalFromScaled (662049313117764339/1000000000000000000:ℚ) (5474586538332,5479361381607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (563705114257224383/1000000000000000000:ℚ) (4328419878039,4333667960875), powerIntervalFromScaled (309499226370135033/500000000000000000:ℚ) (4962425165618,4967459298245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3559503938344,3576410195019), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658)⟩,⟨powerIntervalFromScaled (663547380489824383/1000000000000000000:ℚ) (5492692355864,5497456724562), powerIntervalFromScaled (358411799806735033/500000000000000000:ℚ) (6148681766463,6153010548042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/102789888000:ℚ) (4311995938678,4328666534421), powerIntervalFromScaled (9083191921/12848736000:ℚ) (4695093276532,4711405058447)⟩,⟨powerIntervalFromScaled (584650879610924383/1000000000000000000:ℚ) (4565366935937,4570549803918), powerIntervalFromScaled (320787199790035033/500000000000000000:ℚ) (5229025635435,5233933867242)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (318604559051662769/500000000000000000:ℚ) (5177133290974,5182067601739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (368567005365162769/500000000000000000:ℚ) (6404835016845,6408965596644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/12848736000:ℚ) (4695093276532,4711405058447), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (329090336173512769/500000000000000000:ℚ) (5427917036127,5432718478644)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13290046645990,13307477845325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (336660527465435033/500000000000000000:ℚ) (5611279691885,5615973334296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (293606169823635033/500000000000000000:ℚ) (4594615465972,4599789031123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13290046645990,13307477845325), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (380824135911035033/500000000000000000:ℚ) (6718362438491,6722230315371)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267)⟩,⟨powerIntervalFromScaled (99854841522380219/250000000000000000:ℚ) (2616711846693,2621793233629), powerIntervalFromScaled (25475816162205299/40000000000000000:ℚ) (5173410303396,5178346456349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994), powerIntervalFromScaled (927505853/685265920:ℚ) (19286917796992,19345386225791)⟩,⟨powerIntervalFromScaled (78484799524580219/250000000000000000:ℚ) (1840675077172,1845188539615), powerIntervalFromScaled (22319791484301299/40000000000000000:ℚ) (4264516885265,4269779384852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (72505495951/51394944000:ℚ) (21101224151345,21173963308940)⟩,⟨powerIntervalFromScaled (121770735675780219/250000000000000000:ℚ) (3496561196850,3501882007312), powerIntervalFromScaled (29634099816897299/40000000000000000:ℚ) (6452088199875,6456180580658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267), powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353)⟩,⟨powerIntervalFromScaled (472619098356418643/1000000000000000000:ℚ) (3345926985828,3351232114852), powerIntervalFromScaled (45532780720508373/62500000000000000:ℚ) (6295849920186,6300066674233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19286917796992,19345386225791), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631)⟩,⟨powerIntervalFromScaled (394325008431718643/1000000000000000000:ℚ) (2568100840693,2573157651497), powerIntervalFromScaled (41114169659745873/62500000000000000:ℚ) (5423653349696,5428457193442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72505495951/51394944000:ℚ) (21101224151345,21173963308940), powerIntervalFromScaled (7528801351/5139494400:ℚ) (22898013511628,22985600897669)⟩,⟨powerIntervalFromScaled (575755643867018643/1000000000000000000:ℚ) (4464254004472,4469466933140), powerIntervalFromScaled (53072863166233373/62500000000000000:ℚ) (7875355186264,7878077567149)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647)⟩,⟨powerIntervalFromScaled (590370910402408547/1000000000000000000:ℚ) (4630763238505,4635924934492), powerIntervalFromScaled (730325650196455381/1000000000000000000:ℚ) (6318601362441,6322800350712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21886512124326,21965656661921)⟩,⟨powerIntervalFromScaled (520242977365108547/1000000000000000000:ℚ) (3849689350802,3855010776466), powerIntervalFromScaled (664105805723855381/1000000000000000000:ℚ) (5499446371986,5504206811231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7528801351/5139494400:ℚ) (22898013511628,22985600897669), powerIntervalFromScaled (153358544579/102789888000:ℚ) (23826154872586,23921672274190)⟩,⟨powerIntervalFromScaled (710015891093608547/1000000000000000000:ℚ) (6063564595614,6067955853050), powerIntervalFromScaled (859707366950755381/1000000000000000000:ℚ) (8018580449903,8021143144093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134)⟩,⟨powerIntervalFromScaled (62651843992789933/100000000000000000:ℚ) (5050739742216,5055734410132), powerIntervalFromScaled (192881451541474547/250000000000000000:ℚ) (6846020972264,6849775766920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21886512124326,21965656661921), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713)⟩,⟨powerIntervalFromScaled (56084435483769933/100000000000000000:ℚ) (4296368280967,4301623766644), powerIntervalFromScaled (177509175605949547/250000000000000000:ℚ) (6063824230019,6068215299498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153358544579/102789888000:ℚ) (23826154872586,23921672274190), powerIntervalFromScaled (78070531069/51394944000:ℚ) (24774210198818,24878001258069)⟩,⟨powerIntervalFromScaled (75480862966369933/100000000000000000:ℚ) (6630411419976,6634355168954), powerIntervalFromScaled (227478736939849547/250000000000000000:ℚ) (8711785198956,8713523901715)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785)⟩,⟨powerIntervalFromScaled (330885964848344659/500000000000000000:ℚ) (5471236119639,5476012891711), powerIntervalFromScaled (202966049167453077/250000000000000000:ℚ) (7375146738107,7378396818365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246)⟩,⟨powerIntervalFromScaled (300400272597894659/500000000000000000:ℚ) (4750755969684,4755875356991), powerIntervalFromScaled (188839989353978077/250000000000000000:ℚ) (6637487391541,6641425098437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78070531069/51394944000:ℚ) (24774210198818,24878001258069), powerIntervalFromScaled (158923579697/102789888000:ℚ) (25742240459396,25854653524657)⟩,⟨powerIntervalFromScaled (399484692472144659/500000000000000000:ℚ) (7204654371748,7208073268515), powerIntervalFromScaled (239882223414253077/250000000000000000:ℚ) (9414340032327,9415162232914)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625)⟩,⟨powerIntervalFromScaled (361546103093691761/500000000000000000:ℚ) (6227388720598,6231658214694), powerIntervalFromScaled (6448183692408459/8000000000000000:ℚ) (7297759385978,7301086807074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246), powerIntervalFromScaled (102953149683/68526592000:ℚ) (24188764898749,24287426452815)⟩,⟨powerIntervalFromScaled (333536798651741761/500000000000000000:ℚ) (5535384977481,5540124306440), powerIntervalFromScaled (6016854838960459/8000000000000000:ℚ) (6595770155895,6599743326825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158923579697/102789888000:ℚ) (25742240459396,25854653524657), powerIntervalFromScaled (320629676953/205579776000:ℚ) (26233764997298,26350621151124)⟩,⟨powerIntervalFromScaled (434730003187291761/500000000000000000:ℚ) (8151809810249,8154220641332), powerIntervalFromScaled (7667410597607659/8000000000000000:ℚ) (9398541305572,9399384970793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253)⟩,⟨powerIntervalFromScaled (46286553785034953/62500000000000000:ℚ) (6448683533154,6452778683008), powerIntervalFromScaled (824974757938812161/1000000000000000000:ℚ) (7549775756627,7552847018395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (24188764898749,24287426452815), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835)⟩,⟨powerIntervalFromScaled (42946049553891203/62500000000000000:ℚ) (5780267079504,5784853692463), powerIntervalFromScaled (773710796297012161/1000000000000000000:ℚ) (6874362283267,6878091503556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320629676953/205579776000:ℚ) (26233764997298,26350621151124), powerIntervalFromScaled (1189015421/755808000:ℚ) (26730305728078,26851693796418)⟩,⟨powerIntervalFromScaled (55727300169822453/62500000000000000:ℚ) (8457327348280,8459378129609), powerIntervalFromScaled (982184224955312161/1000000000000000000:ℚ) (9740813712183,9741183872332)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865)⟩,⟨powerIntervalFromScaled (151569471570699519/200000000000000000:ℚ) (6669441314895,6673351601081), powerIntervalFromScaled (843700347969358421/1000000000000000000:ℚ) (7801418697495,7804222043449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25144502765363,25251571526052)⟩,⟨powerIntervalFromScaled (141406559480219519/200000000000000000:ℚ) (6026384935938,6030802942431), powerIntervalFromScaled (795152701088058421/1000000000000000000:ℚ) (7154432831335,7157900350021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1189015421/755808000:ℚ) (26730305728078,26851693796418), powerIntervalFromScaled (326194712071/205579776000:ℚ) (27231870025734,27357879406904)⟩,⟨powerIntervalFromScaled (182729917458719519/200000000000000000:ℚ) (8764068716488,8765741955642), powerIntervalFromScaled (1005783489173258421/1000000000000000000:ℚ) (10084476450799,10084599386171)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965)⟩,⟨powerIntervalFromScaled (774877975115992673/1000000000000000000:ℚ) (6889516781975,6893232257930), powerIntervalFromScaled (215549461359178379/250000000000000000:ℚ) (8052536628068,8055060918619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25144502765363,25251571526052), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447)⟩,⟨powerIntervalFromScaled (726760034012192673/1000000000000000000:ℚ) (6273587190607,6277821213738), powerIntervalFromScaled (204107709696228379/250000000000000000:ℚ) (7435826758871,7439015373872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326194712071/205579776000:ℚ) (27231870025734,27357879406904), powerIntervalFromScaled (32897722963/20557977600:ℚ) (27738465211796,27869185873082)⟩,⟨powerIntervalFromScaled (935496760049292673/1000000000000000000:ℚ) (9071888835592,9073167604410), powerIntervalFromScaled (257305590662103379/250000000000000000:ℚ) (10429113294839,10429748318764)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025)⟩,⟨powerIntervalFromScaled (158335004893609831/200000000000000000:ℚ) (7108768702768,7112279988836), powerIntervalFromScaled (880465402828172461/1000000000000000000:ℚ) (8302981886852,8305216593646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26120238797194,26236064909194)⟩,⟨powerIntervalFromScaled (149263391888289831/200000000000000000:ℚ) (6521727137621,6525762311913), powerIntervalFromScaled (837543516145072461/1000000000000000000:ℚ) (7718393414508,7721286470548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32897722963/20557977600:ℚ) (27738465211796,27869185873082), powerIntervalFromScaled (331759747189/205579776000:ℚ) (28250098556136,28385621030451)⟩,⟨powerIntervalFromScaled (191435350990409831/200000000000000000:ℚ) (9380646324810,9381514256341), powerIntervalFromScaled (1052499128270772461/1000000000000000000:ℚ) (10774948565567,10776114076392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143)⟩,⟨powerIntervalFromScaled (161647370347295993/200000000000000000:ℚ) (7327059705874,7330357983136), powerIntervalFromScaled (898501209802545943/1000000000000000000:ℚ) (8552610553717,8554545753781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26120238797194,26236064909194), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596)⟩,⟨powerIntervalFromScaled (153140412550515993/200000000000000000:ℚ) (6770662428939,6774484397874), powerIntervalFromScaled (858489075647845943/1000000000000000000:ℚ) (8001986275532,8004567661793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331759747189/205579776000:ℚ) (28250098556136,28385621030451), powerIntervalFromScaled (83635566187/51394944000:ℚ) (28766777277765,28907192660351)⟩,⟨powerIntervalFromScaled (195737607729355993/200000000000000000:ℚ) (9690203308323,9690644593597), powerIntervalFromScaled (1075612105023345943/1000000000000000000:ℚ) (11121839816814,11123553621081)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423)⟩,⟨powerIntervalFromScaled (839809717440450807/1000000000000000000:ℚ) (7748920692891,7751780913078), powerIntervalFromScaled (178496899725801847/200000000000000000:ℚ) (8469075779578,8471112393229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596), powerIntervalFromScaled (216108863749/137053184000:ℚ) (26865200584835,26987827278287)⟩,⟨powerIntervalFromScaled (800161746339750807/1000000000000000000:ℚ) (7220366670242,7223770251066), powerIntervalFromScaled (170790305063081847/200000000000000000:ℚ) (7940276455889,7942926916304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83635566187/51394944000:ℚ) (28766777277765,28907192660351), powerIntervalFromScaled (134373409411/82231910400:ℚ) (29027010897291,29169907069562)⟩,⟨powerIntervalFromScaled (1015276991459350807/1000000000000000000:ℚ) (10223626553308,10223954223637), powerIntervalFromScaled (214431900888581847/200000000000000000:ℚ) (11069802141958,11071432682546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668)⟩,⟨powerIntervalFromScaled (848052129893880573/1000000000000000000:ℚ) (7860271530671,7863010510875), powerIntervalFromScaled (901185779886801883/1000000000000000000:ℚ) (8589965922470,8591855389799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (216108863749/137053184000:ℚ) (26865200584835,26987827278287), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27116032731005,27240970965995)⟩,⟨powerIntervalFromScaled (809871439895180573/1000000000000000000:ℚ) (7348716851503,7351993478378), powerIntervalFromScaled (864148182219501883/1000000000000000000:ℚ) (8079159881324,8081653916809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134373409411/82231910400:ℚ) (29027010897291,29169907069562), powerIntervalFromScaled (337324782307/205579776000:ℚ) (29288508545617,29433908490786)⟩,⟨powerIntervalFromScaled (1026052471140780573/1000000000000000000:ℚ) (10382291707520,10382856177664), powerIntervalFromScaled (1083441934698601883/1000000000000000000:ℚ) (11240135102481,11242039499170)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970)⟩,⟨powerIntervalFromScaled (171247001534005191/200000000000000000:ℚ) (7971312543257,7973928350110), powerIntervalFromScaled (909827950269434173/1000000000000000000:ℚ) (8710568444228,8712308665083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27116032731005,27240970965995), powerIntervalFromScaled (43592775091/27410636800:ℚ) (27368122180133,27495394415883)⟩,⟨powerIntervalFromScaled (163907507366565191/200000000000000000:ℚ) (7477197070136,7480343368730), powerIntervalFromScaled (874301961760734173/1000000000000000000:ℚ) (8218211800646,8220545764162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337324782307/205579776000:ℚ) (29288508545617,29433908490786), powerIntervalFromScaled (677432082173/411159552000:ℚ) (29551271111160,29699197881821)⟩,⟨powerIntervalFromScaled (207357023658805191/200000000000000000:ℚ) (10541087815701,10541892804714), powerIntervalFromScaled (1094682308354534173/1000000000000000000:ℚ) (11410644188351,11412826476882)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826)⟩,⟨powerIntervalFromScaled (864358154548988219/1000000000000000000:ℚ) (8082027780569,8084518549357), powerIntervalFromScaled (918410797668168387/1000000000000000000:ℚ) (8830866751211,8832455697794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43592775091/27410636800:ℚ) (27368122180133,27495394415883), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667)⟩,⟨powerIntervalFromScaled (829159858295988219/1000000000000000000:ℚ) (7605790929903,7608803589232), powerIntervalFromScaled (884412670452268387/1000000000000000000:ℚ) (8357415344791,8359585655490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (677432082173/411159552000:ℚ) (29551271111160,29699197881821), powerIntervalFromScaled (170053649933/102789888000:ℚ) (29815299479300,29965776197233)⟩,⟨powerIntervalFromScaled (1047474751398688219/1000000000000000000:ℚ) (10699998828204,10701047985931), powerIntervalFromScaled (1105880429108868387/1000000000000000000:ℚ) (11581312828812,11583776972903)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157)⟩,⟨powerIntervalFromScaled (872421376156652663/1000000000000000000:ℚ) (8192401495788,8194765430032), powerIntervalFromScaled (926934111965280667/1000000000000000000:ℚ) (8950844450824,8952280167288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667), powerIntervalFromScaled (219818887161/137053184000:ℚ) (27876076631292,28008084529638)⟩,⟨powerIntervalFromScaled (838738227193052663/1000000000000000000:ℚ) (7734482250330,7737358022552), powerIntervalFromScaled (894480116713380667/1000000000000000000:ℚ) (8496753855947,8498756998970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170053649933/102789888000:ℚ) (29815299479300,29965776197233), powerIntervalFromScaled (682997117291/411159552000:ℚ) (30080594532403,30233644388378)⟩,⟨powerIntervalFromScaled (1058121190720052663/1000000000000000000:ℚ) (10859008876006,10860305783316), powerIntervalFromScaled (1117036102587380667/1000000000000000000:ℚ) (11752124631532,11754874523093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325)⟩,⟨powerIntervalFromScaled (35216979197209123/40000000000000000:ℚ) (8302418141397,8304653512424), powerIntervalFromScaled (935397684997194017/1000000000000000000:ℚ) (9070485347695,9071765949729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (27876076631292,28008084529638), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690)⟩,⟨powerIntervalFromScaled (33930898726577123/40000000000000000:ℚ) (7863255061031,7865990761225), powerIntervalFromScaled (904504110833694017/1000000000000000000:ℚ) (8636210882138,8638043408421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (682997117291/411159552000:ℚ) (30080594532403,30233644388378), powerIntervalFromScaled (13715592697/8223191040:ℚ) (30347157149845,30502803403425)⟩,⟨powerIntervalFromScaled (42748970331021123/40000000000000000:ℚ) (11018102266662,11019650435681), powerIntervalFromScaled (1128149136307194017/1000000000000000000:ℚ) (11923063378692,11926102838036)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154)⟩,⟨powerIntervalFromScaled (44418363754357717/50000000000000000:ℚ) (8412062365402,8414167511913), powerIntervalFromScaled (471900655259964189/500000000000000000:ℚ) (9189773440005,9190897114421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28389071194378,28525905440347)⟩,⟨powerIntervalFromScaled (42888120377592717/50000000000000000:ℚ) (7992093596310,7994686102259), powerIntervalFromScaled (457242232469614189/500000000000000000:ℚ) (8775770172072,8777428698135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13715592697/8223191040:ℚ) (30347157149845,30502803403425), powerIntervalFromScaled (688562152409/411159552000:ℚ) (30614988208033,30773254187381)⟩,⟨powerIntervalFromScaled (53964188890177717/50000000000000000:ℚ) (11177263480439,11179066354792), powerIntervalFromScaled (569609669821314189/500000000000000000:ℚ) (12094113023231,12097445799299)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945)⟩,⟨powerIntervalFromScaled (896249572591933433/1000000000000000000:ℚ) (8521319007667,8523292335306), powerIntervalFromScaled (952144784174176241/1000000000000000000:ℚ) (9308692915956,9309657920273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28389071194378,28525905440347), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788)⟩,⟨powerIntervalFromScaled (867207873366033433/1000000000000000000:ℚ) (8120982289963,8123428541930), powerIntervalFromScaled (924420992958476241/1000000000000000000:ℚ) (8915415670182,8916896877923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (688562152409/411159552000:ℚ) (30614988208033,30773254187381), powerIntervalFromScaled (43209041873/25697472000:ℚ) (30884088580428,31044997682117)⟩,⟨powerIntervalFromScaled (1089799574731533433/1000000000000000000:ℚ) (11336477166573,11338538121625), powerIntervalFromScaled (1150246523791376241/1000000000000000000:ℚ) (12265257685237,12268887455818)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498)⟩,⟨powerIntervalFromScaled (226017796281491179/250000000000000000:ℚ) (8630173096432,8632013077346), powerIntervalFromScaled (7503342995722121/7812500000000000:ℚ) (9427228150397,9428032812414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788), powerIntervalFromScaled (223528910573/137053184000:ℚ) (28907113074807,29048864914873)⟩,⟨powerIntervalFromScaled (219152173814316179/250000000000000000:ℚ) (8249905770345,8252202770838), powerIntervalFromScaled (29197297205935359/31250000000000000:ℚ) (9055131511906,9056432148384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43209041873/25697472000:ℚ) (30884088580428,31044997682117), powerIntervalFromScaled (40831011031/24185856000:ℚ) (31154459137565,31318034826384)⟩,⟨powerIntervalFromScaled (275067869036441179/250000000000000000:ℚ) (11495728139691,11498050482792), powerIntervalFromScaled (18144226589703617/15625000000000000:ℚ) (12436481648463,12440412020421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123)⟩,⟨powerIntervalFromScaled (455915963528459271/500000000000000000:ℚ) (8738609844943,8740315017340), powerIntervalFromScaled (48432523383267827/50000000000000000:ℚ) (9545363701544,9546006418916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (28907113074807,29048864914873), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167)⟩,⟨powerIntervalFromScaled (442982352242809271/500000000000000000:ℚ) (8378848855626,8380993669169), powerIntervalFromScaled (47208091763487827/50000000000000000:ℚ) (9194902019149,9196018896362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40831011031/24185856000:ℚ) (31154459137565,31318034826384), powerIntervalFromScaled (348454852543/205579776000:ℚ) (31426100747077,31592366555841)⟩,⟨powerIntervalFromScaled (555349655380709271/500000000000000000:ℚ) (11655001376355,11657588347084), powerIntervalFromScaled (58608554411857827/50000000000000000:ℚ) (12607769356977,12612003866479)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665)⟩,⟨powerIntervalFromScaled (459765807205200697/500000000000000000:ℚ) (8846614648235,8848183615940), powerIntervalFromScaled (488406138955733289/500000000000000000:ℚ) (9663084307874,9663563547682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29430209428125,29576970666964)⟩,⟨powerIntervalFromScaled (447637866946500697/500000000000000000:ℚ) (8507796549270,8509786302163), powerIntervalFromScaled (476982893070683289/500000000000000000:ℚ) (9334711695945,9335641690611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348454852543/205579776000:ℚ) (31426100747077,31592366555841), powerIntervalFromScaled (139938444529/82231910400:ℚ) (31699014273715,31867993803079)⟩,⟨powerIntervalFromScaled (560541454447300697/500000000000000000:ℚ) (11814282011750,11817136782170), powerIntervalFromScaled (591534049876433289/500000000000000000:ℚ) (12779105411957,12783647524708)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516)⟩,⟨powerIntervalFromScaled (115896258104977359/125000000000000000:ℚ) (8954173080009,8955604512017), powerIntervalFromScaled (984913137045175457/1000000000000000000:ℚ) (9780374885094,9780689183411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29430209428125,29576970666964), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316)⟩,⟨powerIntervalFromScaled (113067702234264859/125000000000000000:ℚ) (8636734035678,8638565915755), powerIntervalFromScaled (963725184025175457/1000000000000000000:ℚ) (9474545224300,9475285277631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139938444529/82231910400:ℚ) (31699014273715,31867993803079), powerIntervalFromScaled (175618685051/102789888000:ℚ) (31973200579367,32144917497638)⟩,⟨powerIntervalFromScaled (141427762804139859/125000000000000000:ℚ) (11973555336475,11976681011382), powerIntervalFromScaled (1193921354457375457/1000000000000000000:ℚ) (12950474568568,12955327680041)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632)⟩,⟨powerIntervalFromScaled (934747097600132367/1000000000000000000:ℚ) (9061270889664,9062563519688), powerIntervalFromScaled (15514888275729607/15625000000000000:ℚ) (9897220523245,9897368484700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29958367360754,30110230358051)⟩,⟨powerIntervalFromScaled (913762192350232367/1000000000000000000:ℚ) (8765646676038,8767317932425), powerIntervalFromScaled (30419995355893589/31250000000000000:ℚ) (9614387460193,9614934577658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (175618685051/102789888000:ℚ) (31973200579367,32144917497638), powerIntervalFromScaled (705257257763/411159552000:ℚ) (32248660523085,32423138566031)⟩,⟨powerIntervalFromScaled (1141716724809732367/1000000000000000000:ℚ) (12132806793472,12136206410649), powerIntervalFromScaled (37647833505831089/31250000000000000:ℚ) (13121861732973,13127029168647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556)⟩,⟨powerIntervalFromScaled (942262533519139121/1000000000000000000:ℚ) (9167893999406,9169046625423), powerIntervalFromScaled (100093122199366107/100000000000000000:ℚ) (10013586781255,10013606483923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29958367360754,30110230358051), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803)⟩,⟨powerIntervalFromScaled (922937294742439121/1000000000000000000:ℚ) (8894520004336,8896027947200), powerIntervalFromScaled (98310961231836107/100000000000000000:ℚ) (9754223429758,9754574680856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (705257257763/411159552000:ℚ) (32248660523085,32423138566031), powerIntervalFromScaled (354019887661/205579776000:ℚ) (32525394961097,32702657931770)⟩,⟨powerIntervalFromScaled (1151966610975539121/1000000000000000000:ℚ) (12292021975054,12295698505529), powerIntervalFromScaled (121549587441506107/100000000000000000:ℚ) (13293251959459,13298736975061)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425)⟩,⟨powerIntervalFromScaled (949716194972431053/1000000000000000000:ℚ) (9274028501502,9275039985298), powerIntervalFromScaled (15763250969233381/15625000000000000:ℚ) (10129329571197,10129518197563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30491593930738,30648651598032)⟩,⟨powerIntervalFromScaled (932066763945631053/1000000000000000000:ℚ) (9023339723526,9024681723822), powerIntervalFromScaled (31022946640363637/31250000000000000:ℚ) (9894038325596,9894190843614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354019887661/205579776000:ℚ) (32525394961097,32702657931770), powerIntervalFromScaled (710822292881/411159552000:ℚ) (32803404746834,32983476515381)⟩,⟨powerIntervalFromScaled (1162171597373431053/1000000000000000000:ℚ) (12451186620041,12455142968345), powerIntervalFromScaled (19159637253539631/15625000000000000:ℚ) (13464630447637,13470436229380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995)⟩,⟨powerIntervalFromScaled (191421581171270717/200000000000000000:ℚ) (9379660655601,9380529922307), powerIntervalFromScaled (1588598717725199/1562500000000000:ℚ) (10244582518465,10244941260884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30491593930738,30648651598032), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047)⟩,⟨powerIntervalFromScaled (188230088060690717/200000000000000000:ℚ) (9152091701855,9153265191076), powerIntervalFromScaled (195764398271353/195312500000000:ℚ) (10033768485020,10033817503252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (710822292881/411159552000:ℚ) (32803404746834,32983476515381), powerIntervalFromScaled (17840120261/10278988800:ℚ) (33082690730946,33265595234430)⟩,⟨powerIntervalFromScaled (234466304382610717/200000000000000000:ℚ) (12610286610999,12614525615427), powerIntervalFromScaled (7730582664297671/6250000000000000:ℚ) (13635982539768,13642112204600)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654)⟩,⟨powerIntervalFromScaled (964437491563504927/1000000000000000000:ℚ) (9484776886180,9485502923814), powerIntervalFromScaled (1024496385131564937/1000000000000000000:ℚ) (10359331450322,10359861434373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31029896148456,31192241946032)⟩,⟨powerIntervalFromScaled (950188165583704927/1000000000000000000:ℚ) (9280761969338,9281764439253), powerIntervalFromScaled (1011847721069364937/1000000000000000000:ℚ) (10173293183477,10173546477812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17840120261/10278988800:ℚ) (33082690730946,33265595234430), powerIntervalFromScaled (716387327999/411159552000:ℚ) (33363253761327,33549015003541)⟩,⟨powerIntervalFromScaled (1182446223945904927/1000000000000000000:ℚ) (12769307971580,12773832404453), powerIntervalFromScaled (1247525026820264937/1000000000000000000:ℚ) (13807293718166,13813750314010)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437)⟩,⟨powerIntervalFromScaled (485852389479093219/500000000000000000:ℚ) (9589363780072,9589945639074), powerIntervalFromScaled (1032227492177837711/1000000000000000000:ℚ) (10473562354946,10474264639880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31029896148456,31192241946032), powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067)⟩,⟨powerIntervalFromScaled (479589891477343219/500000000000000000:ℚ) (9409336714375,9410165716771), powerIntervalFromScaled (1021336128540837711/1000000000000000000:ℚ) (10312750673415,10313210920653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (716387327999/411159552000:ℚ) (33363253761327,33549015003541), powerIntervalFromScaled (359584922779/205579776000:ℚ) (33645094683128,33833736734419)⟩,⟨powerIntervalFromScaled (596257772120893219/500000000000000000:ℚ) (12928236863957,12933049431888), powerIntervalFromScaled (1258112013576037711/1000000000000000000:ℚ) (13978549602692,13985336108700)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31663557977098,31832184326045)⟩,⟨powerIntervalFromScaled (489454798175720109/500000000000000000:ℚ) (9693408084076,9693844876838), powerIntervalFromScaled (1039896314827950761/1000000000000000000:ℚ) (10587261379107,10588136958306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152)⟩,⟨powerIntervalFromScaled (484062568480520109/500000000000000000:ℚ) (9537802280479,9538455426897), powerIntervalFromScaled (1030778773338650761/1000000000000000000:ℚ) (10452126842162,10452796656294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (359584922779/205579776000:ℚ) (33645094683128,33833736734419), powerIntervalFromScaled (721952363117/411159552000:ℚ) (33928214338782,34119761335870)⟩,⟨powerIntervalFromScaled (601269662481970109/500000000000000000:ℚ) (13087059586319,13092162930479), powerIntervalFromScaled (1268654015810450761/1000000000000000000:ℚ) (14149735948341,14156855275141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31663557977098,31832184326045), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856)⟩,⟨powerIntervalFromScaled (986051773479129311/1000000000000000000:ℚ) (9796896702682,9797187603080), powerIntervalFromScaled (523751334480962467/500000000000000000:ℚ) (10700414825930,10701464627360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227)⟩,⟨powerIntervalFromScaled (977024073502229311/1000000000000000000:ℚ) (9666145163163,9666620124635), powerIntervalFromScaled (520087744349512467/500000000000000000:ℚ) (10591407726924,10592289659383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721952363117/411159552000:ℚ) (33928214338782,34119761335870), powerIntervalFromScaled (181183720169/102789888000:ℚ) (34212613568018,34407089713822)⟩,⟨powerIntervalFromScaled (1212517409647529311/1000000000000000000:ℚ) (13245762570503,13251159266887), powerIntervalFromScaled (639575432129262467/500000000000000000:ℚ) (14320838642902,14328293632853)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32176409818920,32350162579948)⟩,⟨powerIntervalFromScaled (993131141477777449/1000000000000000000:ℚ) (9899816695839,9899960938760), powerIntervalFromScaled (1055046371970257823/1000000000000000000:ℚ) (10813009152731,10814234039407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195)⟩,⟨powerIntervalFromScaled (985876439808777449/1000000000000000000:ℚ) (9794352006907,9794646513686), powerIntervalFromScaled (1049526109294957823/1000000000000000000:ℚ) (10730579511864,10731676051781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (181183720169/102789888000:ℚ) (34212613568018,34407089713822), powerIntervalFromScaled (145503479647/82231910400:ℚ) (34498293207887,34695722771343)⟩,⟨powerIntervalFromScaled (1222449643175777449/1000000000000000000:ℚ) (13404332379650,13410024939349), powerIntervalFromScaled (1289602391109757823/1000000000000000000:ℚ) (14491843704696,14499637132140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32176409818920,32350162579948), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106)⟩,⟨powerIntervalFromScaled (62509220803929011/62500000000000000:ℚ) (10002152157699,10002155276836), powerIntervalFromScaled (531263621364850909/500000000000000000:ℚ) (10925030968937,10926431739381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947)⟩,⟨powerIntervalFromScaled (62167630276366511/62500000000000000:ℚ) (9922409602277,9922521443564), powerIntervalFromScaled (529415235606900909/500000000000000000:ℚ) (10869628525318,10870942099778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145503479647/82231910400:ℚ) (34498293207887,34695722771343), powerIntervalFromScaled (365149957897/205579776000:ℚ) (34785254092773,34985661408662)⟩,⟨powerIntervalFromScaled (77020991984972761/62500000000000000:ℚ) (13562755705988,13568746575459), powerIntervalFromScaled (650004214992650909/500000000000000000:ℚ) (14662737280396,14670871851915)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32693707226182,32872669379845)⟩,⟨powerIntervalFromScaled (50355039075345891/50000000000000000:ℚ) (10103748684522,10103899810227), powerIntervalFromScaled (213989020315948001/200000000000000000:ℚ) (11036467034069,11038044422779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32675326091553,32854102483381)⟩,⟨powerIntervalFromScaled (50172042858565891/50000000000000000:ℚ) (10050231906793,10050304883118), powerIntervalFromScaled (213617682386668001/200000000000000000:ℚ) (11008541237080,11010074211381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (365149957897/205579776000:ℚ) (34785254092773,34985661408662), powerIntervalFromScaled (733082433353/411159552000:ℚ) (35073497054419,35276906523190)⟩,⟨powerIntervalFromScaled (62108797145730891/50000000000000000:ℚ) (13721019368649,13727310929989), powerIntervalFromScaled (262073763182848001/200000000000000000:ℚ) (14833505642910,14841983997585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32693707226182,32872669379845), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (506995361308987231/500000000000000000:ℚ) (10204738092653,10205037809862), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32675326091553,32854102483381), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (506076304577537231/500000000000000000:ℚ) (10177765036220,10178024923865), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (733082433353/411159552000:ℚ) (35073497054419,35276906523190), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35363022921940,35569459009540)⟩,⟨powerIntervalFromScaled (625984852720837231/500000000000000000:ℚ) (13879110311587,13885704882805), powerIntervalFromScaled (660341692655614031/500000000000000000:ℚ) (15004135189337,15012959899007)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T8Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T8Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T8Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T8Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T8Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T8Pack4Fast.wy smallRowParametersB7T8Pack4Fast.wz smallRowParametersB7T8Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6305854273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3479638273129/8000000000000:ℚ)):ℝ)*|v|^p+(((177213/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5324921273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5073809273129/8000000000000:ℚ)):ℝ)*|v|^p+(((48681/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5920804273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5070868273129/8000000000000:ℚ)):ℝ)*|v|^p+(((3479/125000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB7T8Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
