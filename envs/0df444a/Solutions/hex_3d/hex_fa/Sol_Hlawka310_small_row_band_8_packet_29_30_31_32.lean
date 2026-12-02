-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_29_30_31_32
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:53:25.387356+00:00
-- url     : https://prove2.me/submissions/88448bca-8bca-4689-b7b3-bb95f88e0ddb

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

def smallRowParametersB8T29Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(8086574273129/8000000000000:ℚ),(3787614273129/8000000000000:ℚ),(-1559/20000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (31885837/160609200:ℚ) (289895859243,294621026341)⟩,⟨powerIntervalFromScaled (14494792962037231/500000000000000000:ℚ) (57127923653,57553191940), powerIntervalFromScaled (709390394969301391/1000000000000000000:ℚ) (6060159673747,6064519566155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (723704047/6424368000:ℚ) (83808871793,85658938546)⟩,⟨powerIntervalFromScaled (4190443589537231/500000000000000000:ℚ) (9346967350,9441056256), powerIntervalFromScaled (624466467073601391/1000000000000000000:ℚ) (5031598366817,5036563251513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (3978399/2141456000:ℚ) (10449804,11128030)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (567331596679101391/1000000000000000000:ℚ) (4374396558936,4379593094321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (289895859243,294621026341), powerIntervalFromScaled (12240313/200761500:ℚ) (21847184706,22466962455)⟩,⟨powerIntervalFromScaled (261564426118510057/500000000000000000:ℚ) (3886244167425,3891521939172), powerIntervalFromScaled (910017226166502759/1000000000000000000:ℚ) (8714952660140,8716674057005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723704047/6424368000:ℚ) (83808871793,85658938546), powerIntervalFromScaled (379754819/3212184000:ℚ) (93157817491,95168292326)⟩,⟨powerIntervalFromScaled (257929359624960057/500000000000000000:ℚ) (3807712580174,3812995471742), powerIntervalFromScaled (889121017387002759/1000000000000000000:ℚ) (8424583407298,8426657461864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (10449804,11128030), powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309)⟩,⟨powerIntervalFromScaled (241856694075810057/500000000000000000:ℚ) (3466600167937,3471877656117), powerIntervalFromScaled (880554078552002759/1000000000000000000:ℚ) (8306436774109,8308650238603)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (21847184706,22466962455), powerIntervalFromScaled (306312941/1606092000:ℚ) (265500221950,269936081508)⟩,⟨powerIntervalFromScaled (106480319547161771/125000000000000000:ℚ) (7914328500359,7916987173898), powerIntervalFromScaled (7764737477143101/7812500000000000:ℚ) (9910945107417,9911072412410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (93157817491,95168292326), powerIntervalFromScaled (3002232961/12848736000:ℚ) (414189344905,420255187143)⟩,⟨powerIntervalFromScaled (104601330726724271/125000000000000000:ℚ) (7711432917268,7714311107752), powerIntervalFromScaled (30836104181119279/31250000000000000:ℚ) (9807386300918,9807660200773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309), powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067)⟩,⟨powerIntervalFromScaled (97322872952674271/125000000000000000:ℚ) (6941363274054,6945003125262), powerIntervalFromScaled (29844122824894279/31250000000000000:ℚ) (9350579357655,9351480956752)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (265500221950,269936081508), powerIntervalFromScaled (821016319/3212184000:ℚ) (504124159768,511048358220)⟩,⟨powerIntervalFromScaled (188733794282398207/200000000000000000:ℚ) (9189017268775,9190133288437), powerIntervalFromScaled (1012850026611516351/1000000000000000000:ℚ) (10187724051660,10187996516760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (414189344905,420255187143), powerIntervalFromScaled (7487679607/25697472000:ℚ) (671677042459,680010997024)⟩,⟨powerIntervalFromScaled (185354541506318207/200000000000000000:ℚ) (8950006360586,8951432096338), powerIntervalFromScaled (997981114316016351/1000000000000000000:ℚ) (9970563841272,9970606046918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316)⟩,⟨powerIntervalFromScaled (170942369920478207/200000000000000000:ℚ) (7953245153376,7955860863454), powerIntervalFromScaled (940199050520316351/1000000000000000000:ℚ) (9139771045766,9140951616810)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (504124159768,511048358220), powerIntervalFromScaled (74016923/256974720:ℚ) (654899968316,663102344098)⟩,⟨powerIntervalFromScaled (486028436714570491/500000000000000000:ℚ) (9595014935967,9595584539356), powerIntervalFromScaled (1007180109345327123/1000000000000000000:ℚ) (10104758207367,10104909635003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (671677042459,680010997024), powerIntervalFromScaled (968151347/3023232000:ℚ) (826005985388,835465415035)⟩,⟨powerIntervalFromScaled (477410283167720491/500000000000000000:ℚ) (9347846350503,9348751610250), powerIntervalFromScaled (990424821076227123/1000000000000000000:ℚ) (9860632648880,9860831369539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712)⟩,⟨powerIntervalFromScaled (437840386183870491/500000000000000000:ℚ) (8239463600101,8241755022999), powerIntervalFromScaled (918787806812027123/1000000000000000000:ℚ) (8837745115699,8839313177609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (654899968316,663102344098), powerIntervalFromScaled (257351689/803046000:ℚ) (827318342655,836786735516)⟩,⟨powerIntervalFromScaled (60813687104770377/62500000000000000:ℚ) (9608871403291,9609421917031), powerIntervalFromScaled (1008040041506485881/1000000000000000000:ℚ) (10117327596799,10117497298851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (826005985388,835465415035), powerIntervalFromScaled (747574441/2141456000:ℚ) (997815356589,1008371890316)⟩,⟨powerIntervalFromScaled (59741279887270377/62500000000000000:ℚ) (9362701102628,9363586451788), powerIntervalFromScaled (990929439799285881/1000000000000000000:ℚ) (9867962041618,9868150381483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358)⟩,⟨powerIntervalFromScaled (54346433855757877/62500000000000000:ℚ) (8155355266694,8157743486975), powerIntervalFromScaled (912193244896085881/1000000000000000000:ℚ) (8745367580921,8747051227512)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (827318342655,836786735516), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1021823278713,1032521706634)⟩,⟨powerIntervalFromScaled (969521822784131759/1000000000000000000:ℚ) (9558535234668,9559154957756), powerIntervalFromScaled (200906149928995327/200000000000000000:ℚ) (10066064062345,10066159374706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (997815356589,1008371890316), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1187394392136,1199003876263)⟩,⟨powerIntervalFromScaled (952873605821231759/1000000000000000000:ℚ) (9320054700143,9320997119518), powerIntervalFromScaled (197496209650315327/200000000000000000:ℚ) (9817909637027,9818168711644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222)⟩,⟨powerIntervalFromScaled (859285396425331759/1000000000000000000:ℚ) (8015400796683,8017947321836), powerIntervalFromScaled (180308209413455327/200000000000000000:ℚ) (8596796648673,8598663248678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1021823278713,1032521706634), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1238823636239,1250693786140)⟩,⟨powerIntervalFromScaled (240393521541543289/250000000000000000:ℚ) (9444450032826,9445225206357), powerIntervalFromScaled (996663205342229659/1000000000000000000:ℚ) (9951362929807,9951432598645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1187394392136,1199003876263), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1395013527814,1407616839502)⟩,⟨powerIntervalFromScaled (236470445207493289/250000000000000000:ℚ) (9220465588140,9221540187562), powerIntervalFromScaled (980106093999929659/1000000000000000000:ℚ) (9711133390645,9711542137726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569)⟩,⟨powerIntervalFromScaled (211233779055818289/250000000000000000:ℚ) (7820888496631,7823649203389), powerIntervalFromScaled (886863809010929659/1000000000000000000:ℚ) (8393403359881,8395514438275)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1238823636239,1250693786140), powerIntervalFromScaled (144618763/321218400:ℚ) (1741803100066,1755758650758)⟩,⟨powerIntervalFromScaled (92278275452155459/100000000000000000:ℚ) (8893855148870,8895352327819), powerIntervalFromScaled (991938403311474121/1000000000000000000:ℚ) (9882621982449,9882789535675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1395013527814,1407616839502), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1865374537379,1879731761584)⟩,⟨powerIntervalFromScaled (91038544343895459/100000000000000000:ℚ) (8720097010059,8721812032561), powerIntervalFromScaled (976319414153974121/1000000000000000000:ℚ) (9656451847471,9656936593166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605)⟩,⟨powerIntervalFromScaled (79447623253685459/100000000000000000:ℚ) (7149019212712,7152465207898), powerIntervalFromScaled (875681758121574121/1000000000000000000:ℚ) (8239477129931,8241768537158)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1741803100066,1755758650758), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (476754844996812769/500000000000000000:ℚ) (9329131543895,9330061839866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1865374537379,1879731761584), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (470576273131162769/500000000000000000:ℚ) (9153295068124,9154457949848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (412731723183612769/500000000000000000:ℚ) (7559374290297,7562411986963)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T29Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (674132563/803046000:ℚ) (6816645239409,6828583803731)⟩,⟨powerIntervalFromScaled (4448316196269/10000000000000:ℚ) (3067732647566,3072942222495), powerIntervalFromScaled (879316653420968241/1000000000000000000:ℚ) (8289414865571,8291648217636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (306420629/377904000:ℚ) (6317873979069,6331135286124)⟩,⟨powerIntervalFromScaled (1236441178469/2500000000000:ℚ) (3580746426498,3586030865457), powerIntervalFromScaled (879316653420968241/1000000000000000000:ℚ) (8289414865571,8291648217636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598)⟩,⟨powerIntervalFromScaled (1416458945701/5000000000000:ℚ) (1588419368468,1592621301592), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6816645239409,6828583803731), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86859913941375729/125000000000000000:ℚ) (5880181745184,5884666900700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6317873979069,6331135286124), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (88219296023914119/1000000000000000000:ℚ) (289652419300,291129204772), powerIntervalFromScaled (93094554695625729/125000000000000000:ℚ) (6505867491586,6509884621748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66600060070525729/125000000000000000:ℚ) (3991494442494,3996761787140)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (581221784919002759/1000000000000000000:ℚ) (4531498395366,4536651703840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (318410325080689943/500000000000000000:ℚ) (5177459880812,5182356036139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (672626076800902759/1000000000000000000:ℚ) (5607519732971,5612179516546)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23791070911742,23885847826117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (660310591773201391/1000000000000000000:ℚ) (5458382689245,5463129996149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20437428431510,20504549067523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (322180715913801391/1000000000000000000:ℚ) (1916271896443,1920823502899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762)⟩,⟨powerIntervalFromScaled (70189403871693181/1000000000000000000:ℚ) (207509661400,208667547550), powerIntervalFromScaled (710909601537701391/1000000000000000000:ℚ) (6079100521067,6083446780744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23791070911742,23885847826117), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (61863545586987231/500000000000000000:ℚ) (474421381231,476502484428), powerIntervalFromScaled (224746639492707311/250000000000000000:ℚ) (8561287247062,8563197031238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20437428431510,20504549067523), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118259805061032311/250000000000000000:ℚ) (3355578494891,3360844045398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (86946395156937231/500000000000000000:ℚ) (779447532480,782308747648), powerIntervalFromScaled (224746639492707311/250000000000000000:ℚ) (8561287247062,8563197031238)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB8T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T29Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T29Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (322836769/535364000:ℚ) (3303171200440,3319920966580)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (49037531/100380750:ℚ) (2082778899642,2097753177767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3303171200440,3319920966580), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4235517012213,4252164467553)⟩,⟨powerIntervalFromScaled (50079550863610057/500000000000000000:ℚ) (348571224004,350255268864), powerIntervalFromScaled (394500988765997333/1000000000000000000:ℚ) (2574832946472,2579854255190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2082778899642,2097753177767), powerIntervalFromScaled (120138137/214145600:ℚ) (2819993486231,2836340640455)⟩,⟨powerIntervalFromScaled (120870742218510057/500000000000000000:ℚ) (1260331397351,1264085306100), powerIntervalFromScaled (516540218845797333/1000000000000000000:ℚ) (3815052666270,3820335177094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406)⟩,⟨powerIntervalFromScaled (157364845170960057/500000000000000000:ℚ) (1851969856980,1856459713958), powerIntervalFromScaled (588436695394297333/1000000000000000000:ℚ) (4613785824458,4618913353621)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4235517012213,4252164467553), powerIntervalFromScaled (120138137/160609200:ℚ) (5294975297381,5310370635765)⟩,⟨powerIntervalFromScaled (95941537977458537/500000000000000000:ℚ) (899817449943,902934311579), powerIntervalFromScaled (457003422311102759/1000000000000000000:ℚ) (3190944136479,3196182218404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2819993486231,2836340640455), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (176623007189958537/500000000000000000:ℚ) (2191660427473,2196442607422), powerIntervalFromScaled (598555774909302759/1000000000000000000:ℚ) (4729977126122,4735064675484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (211108443672308537/500000000000000000:ℚ) (2842908873506,2848047899210), powerIntervalFromScaled (671408934283202759/1000000000000000000:ℚ) (5592724260851,5597392984222)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5294975297381,5310370635765), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5873157370976,5887447108467)⟩,⟨powerIntervalFromScaled (36261431710174271/125000000000000000:ℚ) (1644338882029,1648606835286), powerIntervalFromScaled (206859976328215701/500000000000000000:ℚ) (2759838980669,2764945580201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4156779648990,4173475215515)⟩,⟨powerIntervalFromScaled (57686080372074271/125000000000000000:ℚ) (3236729743087,3241976662508), powerIntervalFromScaled (287613505921665701/500000000000000000:ℚ) (4463482126291,4468655125548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372)⟩,⟨powerIntervalFromScaled (65819066198861771/125000000000000000:ℚ) (3923400728515,3928675280930), powerIntervalFromScaled (322083584000115701/500000000000000000:ℚ) (5264816735246,5269668893665)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5873157370976,5887447108467), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6174491614265,6188100580110)⟩,⟨powerIntervalFromScaled (64575221759727449/200000000000000000:ℚ) (1922308231187,1926865473488), powerIntervalFromScaled (23971108457561151/62500000000000000:ℚ) (2471123118392,2476088344580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4156779648990,4173475215515), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4407095557336,4423615201594)⟩,⟨powerIntervalFromScaled (99864929330047449/200000000000000000:ℚ) (3631002792064,3636288624542), powerIntervalFromScaled (34698469219973651/62500000000000000:ℚ) (4238346804084,4243574238844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641)⟩,⟨powerIntervalFromScaled (112389709449107449/200000000000000000:ℚ) (4313983282228,4319194299795), powerIntervalFromScaled (38765736969448651/62500000000000000:ℚ) (4982137924768,4987124745830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6174491614265,6188100580110), powerIntervalFromScaled (878544601/1070728000:ℚ) (6484035636338,6496875531301)⟩,⟨powerIntervalFromScaled (79936693703546751/250000000000000000:ℚ) (1895191241846,1899722951340), powerIntervalFromScaled (11831936066200529/31250000000000000:ℚ) (2425058453249,2429996778851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4407095557336,4423615201594), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4665384521998,4681654645581)⟩,⟨powerIntervalFromScaled (125317215846546751/250000000000000000:ℚ) (3651644531159,3656930645825), powerIntervalFromScaled (8677524372051827/15625000000000000:ℚ) (4240418877888,4245645888555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957)⟩,⟨powerIntervalFromScaled (140281061912146751/250000000000000000:ℚ) (4304755625221,4309968748324), powerIntervalFromScaled (9656506386501827/15625000000000000:ℚ) (4955967493858,4960965637192)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6484035636338,6496875531301), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6641897250741,6654318810164)⟩,⟨powerIntervalFromScaled (65868385243518207/200000000000000000:ℚ) (1978719286867,1983327891972), powerIntervalFromScaled (89845203534305681/250000000000000000:ℚ) (2247403142011,2252225725411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4665384521998,4681654645581), powerIntervalFromScaled (18375384511/25697472000:ℚ) (4797531275764,4813648278924)⟩,⟨powerIntervalFromScaled (102681795868318207/200000000000000000:ℚ) (3781364420028,3786648510682), powerIntervalFromScaled (135311481392805681/250000000000000000:ℚ) (4084121027940,4089375895864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530)⟩,⟨powerIntervalFromScaled (114351192136198207/200000000000000000:ℚ) (4424247995617,4429431677979), powerIntervalFromScaled (150287134673580681/250000000000000000:ℚ) (4759894186546,4764970774523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6641897250741,6654318810164), powerIntervalFromScaled (431016251/513949440:ℚ) (6801824355083,6813804682723)⟩,⟨powerIntervalFromScaled (325170508228119711/1000000000000000000:ℚ) (1942266971189,1946842654544), powerIntervalFromScaled (354717218394157037/1000000000000000000:ℚ) (2204988086293,2209780109796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18375384511/25697472000:ℚ) (4797531275764,4813648278924), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4931686040941,4947630616404)⟩,⟨powerIntervalFromScaled (511787914860019711/1000000000000000000:ℚ) (3763960736137,3769245474368), powerIntervalFromScaled (539153815891857037/1000000000000000000:ℚ) (4061113308403,4066371559676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038)⟩,⟨powerIntervalFromScaled (568543238496619711/1000000000000000000:ℚ) (4388031041440,4393224142129), powerIntervalFromScaled (597555254511957037/1000000000000000000:ℚ) (4718448318177,4723540019198)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6801824355083,6813804682723), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6963821217528,6975337147461)⟩,⟨powerIntervalFromScaled (320205374733333409/1000000000000000000:ℚ) (1899157621420,1903693100206), powerIntervalFromScaled (349261346366251489/1000000000000000000:ℚ) (2155691175655,2160446206081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4931686040941,4947630616404), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5067853628031,5083606171237)⟩,⟨powerIntervalFromScaled (509378472355733409/1000000000000000000:ℚ) (3738139760304,3743425246267), powerIntervalFromScaled (536275177780451489/1000000000000000000:ℚ) (4029522739164,4034785330822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180)⟩,⟨powerIntervalFromScaled (564458522461433409/1000000000000000000:ℚ) (4342119536992,4347323959856), powerIntervalFromScaled (593091547648351489/1000000000000000000:ℚ) (4667121811465,4672231503664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6963821217528,6975337147461), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7127892069038,7138920167585)⟩,⟨powerIntervalFromScaled (314450825096776779/1000000000000000000:ℚ) (1849576690363,1854064187915), powerIntervalFromScaled (343017927053716351/1000000000000000000:ℚ) (2099710379755,2104421434835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5067853628031,5083606171237), powerIntervalFromScaled (190739977/256974720:ℚ) (5206038799014,5221579410557)⟩,⟨powerIntervalFromScaled (506184900799576779/1000000000000000000:ℚ) (3704001878907,3709287960031), powerIntervalFromScaled (532614686003416351/1000000000000000000:ℚ) (3989464237907,3994731821716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763)⟩,⟨powerIntervalFromScaled (559505706378976779/1000000000000000000:ℚ) (4286654886175,4291872056905), powerIntervalFromScaled (587761708537916351/1000000000000000000:ℚ) (4606067743556,4611197780787)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7127892069038,7138920167585), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7294041104100,7304557671710)⟩,⟨powerIntervalFromScaled (153955670333970491/500000000000000000:ℚ) (1793736178041,1798167346488), powerIntervalFromScaled (67198379236269509/200000000000000000:ℚ) (2037269282354,2041928753890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5206038799014,5221579410557), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5346246268432,5361554756449)⟩,⟨powerIntervalFromScaled (251105816097020491/500000000000000000:ℚ) (3661667141219,3666953332416), powerIntervalFromScaled (105635444636749509/200000000000000000:ℚ) (3941072094667,3946344938414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662)⟩,⟨powerIntervalFromScaled (276844436386370491/500000000000000000:ℚ) (4221801522740,4227032291603), powerIntervalFromScaled (116314048331489509/200000000000000000:ℚ) (4535461897970,4540614013603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7294041104100,7304557671710), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7462272481413,7472253554523)⟩,⟨powerIntervalFromScaled (18786975032640209/62500000000000000:ℚ) (1731875530350,1736241375770), powerIntervalFromScaled (328188414912127123/1000000000000000000:ℚ) (1968617913843,1973217493371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5346246268432,5361554756449), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5488480704430,5503536586945)⟩,⟨powerIntervalFromScaled (31091456080002709/62500000000000000:ℚ) (3611275368096,3616560773426), powerIntervalFromScaled (522967898478927123/1000000000000000000:ℚ) (3884500103064,3889778013426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652)⟩,⟨powerIntervalFromScaled (34188269275583959/62500000000000000:ℚ) (4147747224673,4152991770518), powerIntervalFromScaled (574521884003227123/1000000000000000000:ℚ) (4455503082117,4460678294242)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7462272481413,7472253554523), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7804998722702,7813835869167)⟩,⟨powerIntervalFromScaled (17207130019451627/62500000000000000:ℚ) (1523593053623,1527714901230), powerIntervalFromScaled (327302790196785881/1000000000000000000:ℚ) (1960873482579,1965466092027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5488480704430,5503536586945), powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354)⟩,⟨powerIntervalFromScaled (29833997955782877/62500000000000000:ℚ) (3400215243257,3405486217806), powerIntervalFromScaled (524681967895085881/1000000000000000000:ℚ) (3903086075940,3908362451376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (32673823547632877/62500000000000000:ℚ) (3882477130485,3887755200221), powerIntervalFromScaled (574311525212585881/1000000000000000000:ℚ) (4453123586063,4458299454136)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7804998722702,7813835869167), powerIntervalFromScaled (397992053/428291200:ℚ) (8515618477022,8521868789719)⟩,⟨powerIntervalFromScaled (220587114475631759/1000000000000000000:ℚ) (1102732341574,1106229010807), powerIntervalFromScaled (318345660943329659/1000000000000000000:ℚ) (1883089332905,1887609467984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6384709435893,6397803601628)⟩,⟨powerIntervalFromScaled (432993633284731759/1000000000000000000:ℚ) (2949374424165,2954549923564), powerIntervalFromScaled (520940640935629659/1000000000000000000:ℚ) (3862554218691,3867833777019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585)⟩,⟨powerIntervalFromScaled (469176702889031759/1000000000000000000:ℚ) (3315685557299,3320945538936), powerIntervalFromScaled (566463718462829659/1000000000000000000:ℚ) (4364638618836,4369837574924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8515618477022,8521868789719), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9260005701688,9263257017587)⟩,⟨powerIntervalFromScaled (17203291783865459/100000000000000000:ℚ) (767316706910,770150738161), powerIntervalFromScaled (264258919233174121/1000000000000000000:ℚ) (1435177584832,1439183776526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6384709435893,6397803601628), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7023303966753,7034645048894)⟩,⟨powerIntervalFromScaled (39489411470795459/100000000000000000:ℚ) (2578576659266,2583599878739), powerIntervalFromScaled (477349823346074121/1000000000000000000:ℚ) (3400276092034,3405547073401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814)⟩,⟨powerIntervalFromScaled (42043222071595459/100000000000000000:ℚ) (2825396963918,2830529447399), powerIntervalFromScaled (513619679764074121/1000000000000000000:ℚ) (3783628344741,3788912342692)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9260005701688,9263257017587), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (119004964447569/3906250000000000:ℚ) (61419004214,61869781240), powerIntervalFromScaled (100844714915712769/500000000000000000:ℚ) (967677068211,970927617063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7023303966753,7034645048894), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (212679801662462769/500000000000000000:ℚ) (2873829116727,2878979316093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (225485668472062769/500000000000000000:ℚ) (3129692464887,3134917246171)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3171855601159/10000000000000:ℚ) (1873087606498,1877598091466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15405464816950,15436033061298)⟩,⟨powerIntervalFromScaled (112718317574420491/500000000000000000:ℚ) (1138273796447,1141831153103), powerIntervalFromScaled (361753344467885881/1000000000000000000:ℚ) (2269078426528,2273916181404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260), powerIntervalFromScaled (473147337/428291200:ℚ) (12425126035886,12437508061324)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61900844470485881/1000000000000000000:ℚ) (172754332229,173764017687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13319299306408,13336823195706)⟩,⟨powerIntervalFromScaled (3444743499770491/500000000000000000:ℚ) (7023110356,7096718991), powerIntervalFromScaled (151832357908685881/1000000000000000000:ℚ) (639504183659,642034103536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15405464816950,15436033061298), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16421461131112,16458866559451)⟩,⟨powerIntervalFromScaled (55988057785798207/200000000000000000:ℚ) (1561081887063,1565250520827), powerIntervalFromScaled (429906704751616351/1000000000000000000:ℚ) (2918752395137,2923917978314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12425126035886,12437508061324), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13331126449415,13348720247959)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118892073602416351/1000000000000000000:ℚ) (447621680583,449622763485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13319299306408,13336823195706), powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701)⟩,⟨powerIntervalFromScaled (14264747574958207/200000000000000000:ℚ) (212419650226,213597760924), powerIntervalFromScaled (231381400276616351/1000000000000000000:ℚ) (1182322593002,1185952953504)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16421461131112,16458866559451), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16942652380311,16983679033950)⟩,⟨powerIntervalFromScaled (89050110263871751/250000000000000000:ℚ) (2218450314531,2223252163463), powerIntervalFromScaled (3430148585468101/7812500000000000:ℚ) (3009834269978,3015028011405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13331126449415,13348720247959), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13797093429108,13817479621491)⟩,⟨powerIntervalFromScaled (11791743221446751/250000000000000000:ℚ) (116202392818,116948123577), powerIntervalFromScaled (3826221177938029/31250000000000000:ℚ) (467234336533,469294199401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701), powerIntervalFromScaled (61962960739/51394944000:ℚ) (15032861130329,15060998428996)⟩,⟨powerIntervalFromScaled (39743532882771751/250000000000000000:ℚ) (683852521315,686491789637), powerIntervalFromScaled (3856108725695577/15625000000000000:ℚ) (1298916374587,1302728798412)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16942652380311,16983679033950), powerIntervalFromScaled (331943657/256974720:ℚ) (17472669435567,17517454588648)⟩,⟨powerIntervalFromScaled (76114280968147449/200000000000000000:ℚ) (2443293689556,2448242813085), powerIntervalFromScaled (29201183205211151/62500000000000000:ℚ) (3295522638929,3300779544192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13797093429108,13817479621491), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14271737807058,14295043060775)⟩,⟨powerIntervalFromScaled (13203101944087449/200000000000000000:ℚ) (189757601871,190840938217), powerIntervalFromScaled (9061111156004901/62500000000000000:ℚ) (597829485443,600252616871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (15032861130329,15060998428996), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909)⟩,⟨powerIntervalFromScaled (37918455968507449/200000000000000000:ℚ) (884190241263,887275292773), powerIntervalFromScaled (17598978450592401/62500000000000000:ℚ) (1574467831289,1578652855518)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17472669435567,17517454588648), powerIntervalFromScaled (5610017971/4282912000:ℚ) (18011534773811,18060217319910)⟩,⟨powerIntervalFromScaled (201691948576549461/500000000000000000:ℚ) (2659839984873,2664902774977), powerIntervalFromScaled (246929607192765701/500000000000000000:ℚ) (3573173896204,3578458037731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14271737807058,14295043060775), powerIntervalFromScaled (614351017/513949440:ℚ) (14755083851702,14781436558439)⟩,⟨powerIntervalFromScaled (41645367151099461/500000000000000000:ℚ) (266352978882,267743211039), powerIntervalFromScaled (82990569119215701/500000000000000000:ℚ) (728261778882,731006394815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16237819329180,16273966899160)⟩,⟨powerIntervalFromScaled (109511216426749461/500000000000000000:ℚ) (1091340903713,1094817775757), powerIntervalFromScaled (157617086155265701/500000000000000000:ℚ) (1856301693535,1860795809975)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (18011534773811,18060217319910), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18284292502603,18334976332215)⟩,⟨powerIntervalFromScaled (55156353162293633/125000000000000000:ℚ) (3031776916683,3036976845380), powerIntervalFromScaled (122811615143714257/250000000000000000:ℚ) (3545632097226,3550914962278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14755083851702,14781436558439), powerIntervalFromScaled (30950421913/25697472000:ℚ) (15000027499434,15027952613526)⟩,⟨powerIntervalFromScaled (14450716635931133/125000000000000000:ℚ) (429688168878,431634422062), powerIntervalFromScaled (40136022176489257/250000000000000000:ℚ) (693726115224,696389155342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16237819329180,16273966899160), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16546928111995,16585198389579)⟩,⟨powerIntervalFromScaled (32984910104406133/125000000000000000:ℚ) (1432170999140,1436173122894), powerIntervalFromScaled (79067166577814257/250000000000000000:ℚ) (1865194532757,1869697347963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18284292502603,18334976332215), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (56485676848549271/125000000000000000:ℚ) (3138950275898,3144177177117), powerIntervalFromScaled (502973666669604423/1000000000000000000:ℚ) (3669774668450,3675060892729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (15000027499434,15027952613526), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (15432364308936771/125000000000000000:ℚ) (472922127685,474998813066), powerIntervalFromScaled (169443139987104423/1000000000000000000:ℚ) (750525186411,753321133227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16546928111995,16585198389579), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (34768621965949271/125000000000000000:ℚ) (1546531858829,1550682489544), powerIntervalFromScaled (331738183112104423/1000000000000000000:ℚ) (1999755344865,2004382508250)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18836471848834,18891264415150)⟩,⟨powerIntervalFromScaled (231058451039413357/500000000000000000:ℚ) (3243159438310,3248407523997), powerIntervalFromScaled (514301565047402759/1000000000000000000:ℚ) (3790957956109,3796241640589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15496470883675,15527639232618)⟩,⟨powerIntervalFromScaled (65452696647813357/500000000000000000:ℚ) (515100760559,517299197401), powerIntervalFromScaled (177939046794202759/1000000000000000000:ℚ) (806044452948,808964323904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17174623270565,17217285607866)⟩,⟨powerIntervalFromScaled (146054643619213357/500000000000000000:ℚ) (1661049934577,1665337082505), powerIntervalFromScaled (346903684319002759/1000000000000000000:ℚ) (2134497101296,2139235731575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18836471848834,18891264415150), powerIntervalFromScaled (1017399767/755808000:ℚ) (19115898927692,19172799342724)⟩,⟨powerIntervalFromScaled (471942088356804321/1000000000000000000:ℚ) (3344231822054,3349495858286), powerIntervalFromScaled (525226664636256673/1000000000000000000:ℚ) (3908998162316,3914274022832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15496470883675,15527639232618), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15747976500756,15780816097388)⟩,⟨powerIntervalFromScaled (137941991840904321/1000000000000000000:ℚ) (555983440194,558295132005), powerIntervalFromScaled (186028340102656673/1000000000000000000:ℚ) (860049914987,863085043707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17174623270565,17217285607866), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389)⟩,⟨powerIntervalFromScaled (305757230529904321/1000000000000000000:ℚ) (1775460515944,1779872709829), powerIntervalFromScaled (361761906102756673/1000000000000000000:ℚ) (2269156763474,2273994572641)⟩⟩])

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (69/128:ℚ) (2583983137277,2599999616876)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19115898927692,19172799342724), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19256448005769,19314415801326)⟩,⟨powerIntervalFromScaled (122675133993427589/250000000000000000:ℚ) (3539885817073,3545168377147), powerIntervalFromScaled (521527273616233969/1000000000000000000:ℚ) (3868900734422,3874179834532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15747976500756,15780816097388), powerIntervalFromScaled (63530941267/51394944000:ℚ) (15874551568109,15908239287556)⟩,⟨powerIntervalFromScaled (38477073320027589/250000000000000000:ℚ) (652298584494,654860492471), powerIntervalFromScaled (180909622239233969/1000000000000000000:ℚ) (825748422033,828710930508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17653706657190,17699792729378)⟩,⟨powerIntervalFromScaled (82108145013102589/250000000000000000:ℚ) (1970754727067,1975356222037), powerIntervalFromScaled (360064966421433969/1000000000000000000:ℚ) (2253646798796,2258473783078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2583983137277,2599999616876), powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19256448005769,19314415801326), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19397554559381,19456598738885)⟩,⟨powerIntervalFromScaled (123853191589283529/250000000000000000:ℚ) (3589582077919,3594866834857), powerIntervalFromScaled (526576679480909987/1000000000000000000:ℚ) (3923663217641,3928937745510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63530941267/51394944000:ℚ) (15874551568109,15908239287556), powerIntervalFromScaled (125027083/100774400:ℚ) (16001675291757,16036219501313)⟩,⟨powerIntervalFromScaled (39305780647783529/250000000000000000:ℚ) (672892932419,675505573863), powerIntervalFromScaled (184538755723709987/1000000000000000000:ℚ) (850022689227,853036796339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17653706657190,17699792729378), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17814987570707,17862239822079)⟩,⟨powerIntervalFromScaled (83784657874808529/250000000000000000:ℚ) (2029726685767,2034379741717), powerIntervalFromScaled (367140787800309987/1000000000000000000:ℚ) (2318539922644,2323411188198)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836), powerIntervalFromScaled (71/128:ℚ) (2750843923107,2767103899467)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19397554559381,19456598738885), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19539218924698,19599348515983)⟩,⟨powerIntervalFromScaled (500021916299105877/1000000000000000000:ℚ) (3638401468014,3643687420961), powerIntervalFromScaled (265761632732290211/500000000000000000:ℚ) (3977544685476,3982813643495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (16001675291757,16036219501313), powerIntervalFromScaled (63996683393/51394944000:ℚ) (16129348033154,16164757126021)⟩,⟨powerIntervalFromScaled (160433989536705877/1000000000000000000:ℚ) (693032242096,695693618278), powerIntervalFromScaled (94032063234190211/500000000000000000:ℚ) (873813574858,876877284911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17814987570707,17862239822079), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17977062705195,18025493674699)⟩,⟨powerIntervalFromScaled (341765217431705877/1000000000000000000:ℚ) (2088534043742,2093236064279), powerIntervalFromScaled (187068890668090211/500000000000000000:ℚ) (2383276808592,2388189648074)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2750843923107,2767103899467), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19539218924698,19599348515983), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19681441436970,19742665492227)⟩,⟨powerIntervalFromScaled (504527613362295661/1000000000000000000:ℚ) (3686325063190,3691611275221), powerIntervalFromScaled (536366630857846717/1000000000000000000:ℚ) (4030525164077,4035787623455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63996683393/51394944000:ℚ) (16129348033154,16164757126021), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16257570152673,16293852547893)⟩,⟨powerIntervalFromScaled (163540524207895661/1000000000000000000:ℚ) (712693971558,715402113844), powerIntervalFromScaled (191485336424446717/1000000000000000000:ℚ) (897098003410,900209357706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17977062705195,18025493674699), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292)⟩,⟨powerIntervalFromScaled (348311991411995661/1000000000000000000:ℚ) (2147149082653,2151897539326), powerIntervalFromScaled (381055574064346717/1000000000000000000:ℚ) (2447829281786,2452781060625)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19681441436970,19742665492227), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19824222430529,19886550026255)⟩,⟨powerIntervalFromScaled (12723237242009291/25000000000000000:ℚ) (3733334384730,3738619981636), powerIntervalFromScaled (54110637987883311/100000000000000000:ℚ) (4082585119450,4087840219041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16257570152673,16293852547893), powerIntervalFromScaled (21487475173/17131648000:ℚ) (16386342009611,16423506152009)⟩,⟨powerIntervalFromScaled (4163559031266791/25000000000000000:ℚ) (731856550816,734609520455), powerIntervalFromScaled (19480199245423311/100000000000000000:ℚ) (919853796024,923010872447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18303598011596,18354424205778)⟩,⟨powerIntervalFromScaled (8869465286546791/25000000000000000:ℚ) (2205544799055,2210337231212), powerIntervalFromScaled (38789379783113311/100000000000000000:ℚ) (2512169847616,2517158003830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19824222430529,19886550026255), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19967562238801,20031002475741)⟩,⟨powerIntervalFromScaled (256613590920572957/500000000000000000:ℚ) (3779411392645,3784695561709), powerIntervalFromScaled (2131805162290069/3906250000000000:ℚ) (4133705450922,4138952396021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21487475173/17131648000:ℚ) (16386342009611,16423506152009), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16515663962201,16553718322318)⟩,⟨powerIntervalFromScaled (84719569874672957/500000000000000000:ℚ) (750499340291,753295228072), powerIntervalFromScaled (6187928318873677/31250000000000000:ℚ) (942059635283,945260547779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18303598011596,18354424205778), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18468059365742,18520102151954)⟩,⟨powerIntervalFromScaled (180582369973922957/500000000000000000:ℚ) (2263694873183,2268528887757), powerIntervalFromScaled (12332877786486177/31250000000000000:ℚ) (2576271663401,2581293707350)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19967562238801,20031002475741), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20111461194306,20176023197401)⟩,⟨powerIntervalFromScaled (258710165387671909/500000000000000000:ℚ) (3824538479377,3829820468127), powerIntervalFromScaled (550273469557565133/1000000000000000000:ℚ) (4183867484998,4189105546120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16515663962201,16553718322318), powerIntervalFromScaled (12985633529/10278988800:ℚ) (16645536367615,16684489441649)⟩,⟨powerIntervalFromScaled (86115251557671909/500000000000000000:ℚ) (768602593507,771439519298), powerIntervalFromScaled (201120093982365133/1000000000000000000:ℚ) (963695033380,966937931345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18468059365742,18520102151954), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18633317305351,18686589393517)⟩,⟨powerIntervalFromScaled (183735021734721909/500000000000000000:ℚ) (2321573640147,2326446911395), powerIntervalFromScaled (401330089169165133/1000000000000000000:ℚ) (2640108512202,2645162026293)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20111461194306,20176023197401), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20255919628668,20321612547001)⟩,⟨powerIntervalFromScaled (521508581647556299/1000000000000000000:ℚ) (3868698463868,3873977578813), powerIntervalFromScaled (554700042171657819/1000000000000000000:ℚ) (4233052969581,4238281481226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12985633529/10278988800:ℚ) (16645536367615,16684489441649), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16775959581974,16815819891714)⟩,⟨powerIntervalFromScaled (174916098978456299/1000000000000000000:ℚ) (786147423549,789023535731), powerIntervalFromScaled (204120776642957819/1000000000000000000:ℚ) (984740303315,988023370887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18633317305351,18686589393517), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073)⟩,⟨powerIntervalFromScaled (373694192752056299/1000000000000000000:ℚ) (2379156063337,2384066332512), powerIntervalFromScaled (407927443378857819/1000000000000000000:ℚ) (2703654778547,2708737416889)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20255919628668,20321612547001), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20400937872615,20467770879356)⟩,⟨powerIntervalFromScaled (525491583753154129/1000000000000000000:ℚ) (3911874586022,3917150191369), powerIntervalFromScaled (55902146209625211/100000000000000000:ℚ) (4281244068546,4286462427944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16775959581974,16815819891714), powerIntervalFromScaled (65393909771/51394944000:ℚ) (16906933960351,16947710053120)⟩,⟨powerIntervalFromScaled (177495579083754129/1000000000000000000:ℚ) (803115772880,806029247687), powerIntervalFromScaled (20701537947265211/100000000000000000:ℚ) (1005176532797,1008497988081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18966225283635,19021994275156)⟩,⟨powerIntervalFromScaled (379836862544554129/1000000000000000000:ℚ) (2436417709797,2441362784784), powerIntervalFromScaled (41444380167625211/100000000000000000:ℚ) (2766885425920,2771994913937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20400937872615,20467770879356), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20546516255990,20614498548346)⟩,⟨powerIntervalFromScaled (105873798083584699/200000000000000000:ℚ) (3954050501491,3959322017851), powerIntervalFromScaled (112647471275905741/200000000000000000:ℚ) (4328423356650,4333631022486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65393909771/51394944000:ℚ) (16906933960351,16947710053120), powerIntervalFromScaled (32813390417/25697472000:ℚ) (17038459856782,17080160305372)⟩,⟨powerIntervalFromScaled (35993719838304699/200000000000000000:ℚ) (819490386164,822439426941), powerIntervalFromScaled (41960706416425741/200000000000000000:ℚ) (1024985560591,1028343654801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18966225283635,19021994275156), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241)⟩,⟨powerIntervalFromScaled (77179546303984699/200000000000000000:ℚ) (2493334727410,2498312482309), powerIntervalFromScaled (84175763633805741/200000000000000000:ℚ) (2829775975820,2834910109824)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20546516255990,20614498548346), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20692655107751,20761795906912)⟩,⟨powerIntervalFromScaled (533140458901959121/1000000000000000000:ℚ) (3995210276815,4000477179886), powerIntervalFromScaled (283673678152767029/500000000000000000:ℚ) (4374573814751,4379770305874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (17038459856782,17080160305372), powerIntervalFromScaled (21953217299/17131648000:ℚ) (17170537624269,17213171026882)⟩,⟨powerIntervalFromScaled (182334818981159121/1000000000000000000:ℚ) (835254785783,838237622157), powerIntervalFromScaled (106242434151267029/500000000000000000:ℚ) (1044149955063,1047542971607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19302326612311,19360643854760)⟩,⟨powerIntervalFromScaled (391876482179759121/1000000000000000000:ℚ) (2549883823711,2554892198383), powerIntervalFromScaled (213616075545167029/500000000000000000:ℚ) (2892302488296,2897459135022)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20692655107751,20761795906912), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20839354755980,20909663307066)⟩,⟨powerIntervalFromScaled (268402825153258537/500000000000000000:ℚ) (4035338384857,4040600204097), powerIntervalFromScaled (285675548646618601/500000000000000000:ℚ) (4419678825320,4424863719442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21953217299/17131648000:ℚ) (17170537624269,17213171026882), powerIntervalFromScaled (826156537/642436800:ℚ) (17303167614789,17346742594977)⟩,⟨powerIntervalFromScaled (92296950979158537/500000000000000000:ℚ) (850393249779,853408136770), powerIntervalFromScaled (107529513042168601/500000000000000000:ℚ) (1062652994733,1066079248230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19302326612311,19360643854760), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120)⟩,⟨powerIntervalFromScaled (198886400381258537/500000000000000000:ℚ) (2606042246197,2611079245773), powerIntervalFromScaled (216751731349318601/500000000000000000:ℚ) (2954441543793,2959618639895)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20839354755980,20909663307066), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21134437749818,21207109635570)⟩,⟨powerIntervalFromScaled (529089787764661121/1000000000000000000:ℚ) (3951008766754,3956280599708), powerIntervalFromScaled (590149072366997333/1000000000000000000:ℚ) (4633384075002,4638505152309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17303167614789,17346742594977), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17570085667749,17615569774841)⟩,⟨powerIntervalFromScaled (175471073645561121/1000000000000000000:ℚ) (789788533068,792672706643), powerIntervalFromScaled (230995086294097333/1000000000000000000:ℚ) (1179444185958,1183069849012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928)⟩,⟨powerIntervalFromScaled (392311935434661121/1000000000000000000:ℚ) (2554018047766,2559028589841), powerIntervalFromScaled (456909398702797333/1000000000000000000:ℚ) (3189986530621,3195224417683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21134437749818,21207109635570), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21431767844809,21506840331568)⟩,⟨powerIntervalFromScaled (535558596933959881/1000000000000000000:ℚ) (4021670950788,4026934566179), powerIntervalFromScaled (298868143825237959/500000000000000000:ℚ) (4720533673257,4725624626310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17570085667749,17615569774841), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17839216811212,17886644842114)⟩,⟨powerIntervalFromScaled (179123388727059881/1000000000000000000:ℚ) (813882306650,816819220065), powerIntervalFromScaled (117858369352537959/500000000000000000:ℚ) (1214775775046,1218458406206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899)⟩,⟨powerIntervalFromScaled (403362448759359881/1000000000000000000:ℚ) (2659633685904,2664696380115), powerIntervalFromScaled (234600922391787959/500000000000000000:ℚ) (3315944742895,3321204762929)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21431767844809,21506840331568), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21731347634551,21808858178238)⟩,⟨powerIntervalFromScaled (541595611683273317/1000000000000000000:ℚ) (4087970643107,4093224926733), powerIntervalFromScaled (604892934387760869/1000000000000000000:ℚ) (4803204085035,4808264326850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17839216811212,17886644842114), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18110563824738,18159970777010)⟩,⟨powerIntervalFromScaled (182340508323573317/1000000000000000000:ℚ) (835292803424,838275720780), powerIntervalFromScaled (240004194264960869/1000000000000000000:ℚ) (1247140960102,1250874478159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748)⟩,⟨powerIntervalFromScaled (414076945654073317/1000000000000000000:ℚ) (2763313490391,2768421517423), powerIntervalFromScaled (481161203038760869/1000000000000000000:ℚ) (3439951711182,3445226805952)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21731347634551,21808858178238), powerIntervalFromScaled (9230075677/6424368000:ℚ) (22033179699091,22113165944392)⟩,⟨powerIntervalFromScaled (547198304646074001/1000000000000000000:ℚ) (4149804648818,4155048837382), powerIntervalFromScaled (305808131874123523/500000000000000000:ℚ) (4881278919195,4886308281085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18110563824738,18159970777010), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18384129472089,18435550543012)⟩,⟨powerIntervalFromScaled (185119923664774001/1000000000000000000:ℚ) (853930455794,856952775485), powerIntervalFromScaled (121927361805123523/500000000000000000:ℚ) (1276434937698,1280213471475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111)⟩,⟨powerIntervalFromScaled (424453095374774001/1000000000000000000:ℚ) (2864899464890,2870046486647), powerIntervalFromScaled (246392466910073523/500000000000000000:ℚ) (3561841479885,3567125133235)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (22033179699091,22113165944392), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22337266605082,22419766384646)⟩,⟨powerIntervalFromScaled (552364199754384909/1000000000000000000:ℚ) (4207075927610,4212309585602), powerIntervalFromScaled (154475895823330251/250000000000000000:ℚ) (4954647755223,4959646464280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18384129472089,18435550543012), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18659916501433,18713387087087)⟩,⟨powerIntervalFromScaled (187459177054184909/1000000000000000000:ℚ) (869716425511,872771660340), powerIntervalFromScaled (61816413384355251/250000000000000000:ℚ) (1302562476484,1306380343699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989)⟩,⟨powerIntervalFromScaled (434488616898884909/1000000000000000000:ℚ) (2964240591765,2969420740260), powerIntervalFromScaled (126017638056905251/250000000000000000:ℚ) (3681454677592,3686740904328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22337266605082,22419766384646), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22643610905936,22728662239575)⟩,⟨powerIntervalFromScaled (139272717524104767/250000000000000000:ℚ) (4259693522352,4264916518512), powerIntervalFromScaled (155938063644961213/250000000000000000:ℚ) (5023206067752,5028174723890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18659916501433,18713387087087), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18937927645537,18993483339883)⟩,⟨powerIntervalFromScaled (47338964932879767/250000000000000000:ℚ) (882582353039,885664109165), powerIntervalFromScaled (62558591152661213/250000000000000000:ℚ) (1325437683410,1329289368544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173)⟩,⟨powerIntervalFromScaled (111045319202179767/250000000000000000:ℚ) (3061192475984,3066400341556), powerIntervalFromScaled (128753906434911213/250000000000000000:ℚ) (3798638201849,3803921536031)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22643610905936,22728662239575), powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527)⟩,⟨powerIntervalFromScaled (267178319538060057/500000000000000000:ℚ) (4008511562385,4013776844148), powerIntervalFromScaled (660509175982342107/1000000000000000000:ℚ) (5460777443808,5465523391088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18937927645537,18993483339883), powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866)⟩,⟨powerIntervalFromScaled (81894156518110057/500000000000000000:ℚ) (714269698292,716981554417), powerIntervalFromScaled (281220728716242107/1000000000000000000:ℚ) (1571508543405,1575689958260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080)⟩,⟨powerIntervalFromScaled (213254795237960057/500000000000000000:ℚ) (2885169752355,2890323929843), powerIntervalFromScaled (562260477437642107/1000000000000000000:ℚ) (4317476818257,4322687031282)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23891612671150,23987254135072)⟩,⟨powerIntervalFromScaled (270122604641517077/500000000000000000:ℚ) (4073110673753,4078367184063), powerIntervalFromScaled (670451222668701391/1000000000000000000:ℚ) (5581091051908,5585766764919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866), powerIntervalFromScaled (1179165737/856582400:ℚ) (20072267496362,20136523491386)⟩,⟨powerIntervalFromScaled (82000169273467077/500000000000000000:ℚ) (715618869163,718333901180), powerIntervalFromScaled (285378158300101391/1000000000000000000:ℚ) (1605512631320,1609735041039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672)⟩,⟨powerIntervalFromScaled (221406837903067077/500000000000000000:ℚ) (3047453528649,3052657737960), powerIntervalFromScaled (583085299628701391/1000000000000000000:ℚ) (4552707506248,4557854373885)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23891612671150,23987254135072), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24529223363309,24630392820315)⟩,⟨powerIntervalFromScaled (34020629037585683/62500000000000000:ℚ) (4118112907411,4123362436486), powerIntervalFromScaled (678599562886435531/1000000000000000000:ℚ) (5680310767846,5684925756254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20072267496362,20136523491386), powerIntervalFromScaled (527069327/377904000:ℚ) (20652852061594,20721676850271)⟩,⟨powerIntervalFromScaled (10149721695160683/62500000000000000:ℚ) (705427119873,708118069816), powerIntervalFromScaled (287727965882035531/1000000000000000000:ℚ) (1624832942522,1629078181853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345)⟩,⟨powerIntervalFromScaled (28606408328779433/62500000000000000:ℚ) (3198067232344,3203306750798), powerIntervalFromScaled (602512852289435531/1000000000000000000:ℚ) (4775660358103,4780731060768)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24529223363309,24630392820315), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25831763209197,25944461795771)⟩,⟨powerIntervalFromScaled (482349355433193181/1000000000000000000:ℚ) (3452349673367,3457625918390), powerIntervalFromScaled (375551249812789859/500000000000000000:ℚ) (6586891276786,6590841300111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20652852061594,20721676850271), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21840955965049,21919363315608)⟩,⟨powerIntervalFromScaled (94712225261693181/1000000000000000000:ℚ) (321268042355,322857989800), powerIntervalFromScaled (174296325804639859/500000000000000000:ℚ) (2149673292572,2154423696880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922)⟩,⟨powerIntervalFromScaled (406915796488593181/1000000000000000000:ℚ) (2693879690382,2698957989567), powerIntervalFromScaled (349384887370339859/500000000000000000:ℚ) (5928266795378,5932719248080)⟩⟩])

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25831763209197,25944461795771), powerIntervalFromScaled (3387186643/2141456000:ℚ) (27170857219537,27295725374104)⟩,⟨powerIntervalFromScaled (47579984738552663/100000000000000000:ℚ) (3384182638148,3389451761918), powerIntervalFromScaled (190031079693282311/250000000000000000:ℚ) (6702619225977,6706470923708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21840955965049,21919363315608), powerIntervalFromScaled (1885184137/1284873600:ℚ) (23065110971665,23153704279248)⟩,⟨powerIntervalFromScaled (7671912297072663/100000000000000000:ℚ) (236260725310,237534777961), powerIntervalFromScaled (86480552321882311/250000000000000000:ℚ) (2125693619189,2130425348536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967)⟩,⟨powerIntervalFromScaled (42392996674262663/100000000000000000:ℚ) (2859750309618,2864895480888), powerIntervalFromScaled (183287463339857311/250000000000000000:ℚ) (6358498378989,6362633841413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (27170857219537,27295725374104), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (230852860976737231/500000000000000000:ℚ) (3238950907270,3244198231654), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (23065110971665,23153704279248), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (25565548583137231/500000000000000000:ℚ) (130719034935,131535690947), powerIntervalFromScaled (167871518261398209/500000000000000000:ℚ) (2035068531049,2039726134822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (217488328797337231/500000000000000000:ℚ) (2969098771298,2974280415849), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T29Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T29Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T29Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T29Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T29Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T29Pack4Fast.wy smallRowParametersB8T29Pack4Fast.wz smallRowParametersB8T29Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T30Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8536913273129/8000000000000:ℚ),(3209313273129/8000000000000:ℚ),(-57229/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1062839709340202759/1000000000000000000:ℚ) (10928322746926,10929717873778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (379754819/3212184000:ℚ) (93157817491,95168292326)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (977915781444502759/1000000000000000000:ℚ) (9679492347040,9679945124102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (12240313/200761500:ℚ) (21847184706,22466962455)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1062839709340202759/1000000000000000000:ℚ) (10928322746926,10929717873778)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057), powerIntervalFromScaled (1530954473/12848736000:ℚ) (94768301193,96805955717)⟩,⟨powerIntervalFromScaled (108644446119549271/125000000000000000:ℚ) (8150056105297,8152450382672), powerIntervalFromScaled (7781768337824351/7812500000000000:ℚ) (9942671000267,9942753083769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (93157817491,95168292326), powerIntervalFromScaled (3002232961/12848736000:ℚ) (414189344905,420255187143)⟩,⟨powerIntervalFromScaled (104601330726724271/125000000000000000:ℚ) (7711432917268,7714311107752), powerIntervalFromScaled (30836104181119279/31250000000000000:ℚ) (9807386300918,9807660200773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (21847184706,22466962455), powerIntervalFromScaled (306312941/1606092000:ℚ) (265500221950,269936081508)⟩,⟨powerIntervalFromScaled (106480319547161771/125000000000000000:ℚ) (7914328500359,7916987173898), powerIntervalFromScaled (7764737477143101/7812500000000000:ℚ) (9910945107417,9911072412410)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (94768301193,96805955717), powerIntervalFromScaled (1515040877/8565824000:ℚ) (225094506645,229027875378)⟩,⟨powerIntervalFromScaled (194374203939238207/200000000000000000:ℚ) (9592338993027,9592912279680), powerIntervalFromScaled (1029923218687216351/1000000000000000000:ℚ) (10438829688844,10439474384535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (414189344905,420255187143), powerIntervalFromScaled (7487679607/25697472000:ℚ) (671677042459,680010997024)⟩,⟨powerIntervalFromScaled (185354541506318207/200000000000000000:ℚ) (8950006360586,8951432096338), powerIntervalFromScaled (997981114316016351/1000000000000000000:ℚ) (9970563841272,9970606046918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (265500221950,269936081508), powerIntervalFromScaled (821016319/3212184000:ℚ) (504124159768,511048358220)⟩,⟨powerIntervalFromScaled (188733794282398207/200000000000000000:ℚ) (9189017268775,9190133288437), powerIntervalFromScaled (1012850026611516351/1000000000000000000:ℚ) (10187724051660,10187996516760)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (225094506645,229027875378), powerIntervalFromScaled (10573458947/51394944000:ℚ) (313414974691,318410056618)⟩,⟨powerIntervalFromScaled (503263051088570491/500000000000000000:ℚ) (10095202046221,10095339595386), powerIntervalFromScaled (1035083074657627123/1000000000000000000:ℚ) (10515095015171,10515854495985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (671677042459,680010997024), powerIntervalFromScaled (968151347/3023232000:ℚ) (826005985388,835465415035)⟩,⟨powerIntervalFromScaled (477410283167720491/500000000000000000:ℚ) (9347846350503,9348751610250), powerIntervalFromScaled (990424821076227123/1000000000000000000:ℚ) (9860632648880,9860831369539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (504124159768,511048358220), powerIntervalFromScaled (74016923/256974720:ℚ) (654899968316,663102344098)⟩,⟨powerIntervalFromScaled (486028436714570491/500000000000000000:ℚ) (9595014935967,9595584539356), powerIntervalFromScaled (1007180109345327123/1000000000000000000:ℚ) (10104758207367,10104909635003)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (10573458947/51394944000:ℚ) (313414974691,318410056618), powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249)⟩,⟨powerIntervalFromScaled (63394192600189127/62500000000000000:ℚ) (10209078930893,10209382708035), powerIntervalFromScaled (1042188540868985881/1000000000000000000:ℚ) (10620401816463,10621321100239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (826005985388,835465415035), powerIntervalFromScaled (747574441/2141456000:ℚ) (997815356589,1008371890316)⟩,⟨powerIntervalFromScaled (59741279887270377/62500000000000000:ℚ) (9362701102628,9363586451788), powerIntervalFromScaled (990929439799285881/1000000000000000000:ℚ) (9867962041618,9868150381483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (654899968316,663102344098), powerIntervalFromScaled (257351689/803046000:ℚ) (827318342655,836786735516)⟩,⟨powerIntervalFromScaled (60813687104770377/62500000000000000:ℚ) (9608871403291,9609421917031), powerIntervalFromScaled (1008040041506485881/1000000000000000000:ℚ) (10117327596799,10117497298851)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249), powerIntervalFromScaled (265487967/1007744000:ℚ) (538668053069,545901481956)⟩,⟨powerIntervalFromScaled (1018183845251931759/1000000000000000000:ℚ) (10265965736108,10266353238289), powerIntervalFromScaled (209096438830255327/200000000000000000:ℚ) (10669326966854,10670321007028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (997815356589,1008371890316), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1187394392136,1199003876263)⟩,⟨powerIntervalFromScaled (952873605821231759/1000000000000000000:ℚ) (9320054700143,9320997119518), powerIntervalFromScaled (197496209650315327/200000000000000000:ℚ) (9817909637027,9818168711644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (827318342655,836786735516), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1021823278713,1032521706634)⟩,⟨powerIntervalFromScaled (969521822784131759/1000000000000000000:ℚ) (9558535234668,9559154957756), powerIntervalFromScaled (200906149928995327/200000000000000000:ℚ) (10066064062345,10066159374706)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (538668053069,545901481956), powerIntervalFromScaled (7511550001/25697472000:ℚ) (676375335749,684745790219)⟩,⟨powerIntervalFromScaled (254542221439568289/250000000000000000:ℚ) (10265746033297,10266133211248), powerIntervalFromScaled (1044978727906629659/1000000000000000000:ℚ) (10661843728912,10662826313920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1187394392136,1199003876263), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1395013527814,1407616839502)⟩,⟨powerIntervalFromScaled (236470445207493289/250000000000000000:ℚ) (9220465588140,9221540187562), powerIntervalFromScaled (980106093999929659/1000000000000000000:ℚ) (9711133390645,9711542137726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1021823278713,1032521706634), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1238823636239,1250693786140)⟩,⟨powerIntervalFromScaled (240393521541543289/250000000000000000:ℚ) (9444450032826,9445225206357), powerIntervalFromScaled (996663205342229659/1000000000000000000:ℚ) (9951362929807,9951432598645)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (676375335749,684745790219), powerIntervalFromScaled (16506313687/51394944000:ℚ) (831262208056,840757479424)⟩,⟨powerIntervalFromScaled (101428287165495459/100000000000000000:ℚ) (10208723990714,10209027246892), powerIntervalFromScaled (1040703597337475853/1000000000000000000:ℚ) (10598366980362,10599252701388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1395013527814,1407616839502), powerIntervalFromScaled (7463809213/17131648000:ℚ) (1620926930675,1634450694368)⟩,⟨powerIntervalFromScaled (93491355016055459/100000000000000000:ℚ) (9064917678628,9066195637168), powerIntervalFromScaled (968839778130975853/1000000000000000000:ℚ) (9548727987890,9549361151200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1238823636239,1250693786140), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1478698811109,1491661316496)⟩,⟨powerIntervalFromScaled (94919248794775459/100000000000000000:ℚ) (9267580205021,9268592462619), powerIntervalFromScaled (984458767288475853/1000000000000000000:ℚ) (9774107975486,9774428651082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (831262208056,840757479424), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243)⟩,⟨powerIntervalFromScaled (1006555570138592109/1000000000000000000:ℚ) (10095632562460,10095770736586), powerIntervalFromScaled (1032694546129774121/1000000000000000000:ℚ) (10479769700911,10480475915049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/17131648000:ℚ) (1620926930675,1634450694368), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1865374537379,1879731761584)⟩,⟨powerIntervalFromScaled (920005427704492109/1000000000000000000:ℚ) (8854835070791,8856381597174), powerIntervalFromScaled (953728073867874121/1000000000000000000:ℚ) (9332248495868,9333174625789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1478698811109,1491661316496), powerIntervalFromScaled (144618763/321218400:ℚ) (1741803100066,1755758650758)⟩,⟨powerIntervalFromScaled (932402738787092109/1000000000000000000:ℚ) (9029427400622,9030751224246), powerIntervalFromScaled (967950885824474121/1000000000000000000:ℚ) (9535951193085,9536601844530)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243), powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616)⟩,⟨powerIntervalFromScaled (905056453961111/976562500000000:ℚ) (8950078223403,8951503867397), powerIntervalFromScaled (513663042909612769/500000000000000000:ℚ) (10400508631890,10401095954003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1865374537379,1879731761584), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (470576273131162769/500000000000000000:ℚ) (9153295068124,9154457949848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1741803100066,1755758650758), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (476754844996812769/500000000000000000:ℚ) (9329131543895,9330061839866)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949)⟩,⟨powerIntervalFromScaled (6733891476051/10000000000000:ℚ) (5616801817924,5621455964423), powerIntervalFromScaled (995250692070768241/1000000000000000000:ℚ) (9930796634166,9930895660188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (306420629/377904000:ℚ) (6317873979069,6331135286124)⟩,⟨powerIntervalFromScaled (1236441178469/2500000000000:ℚ) (3580746426498,3586030865457), powerIntervalFromScaled (879316653420968241/1000000000000000000:ℚ) (8289414865571,8291648217636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (674132563/803046000:ℚ) (6816645239409,6828583803731)⟩,⟨powerIntervalFromScaled (4448316196269/10000000000000:ℚ) (3067732647566,3072942222495), powerIntervalFromScaled (879316653420968241/1000000000000000000:ℚ) (8289414865571,8291648217636)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651)⟩,⟨powerIntervalFromScaled (333751671196814119/1000000000000000000:ℚ) (2017485175682,2022127733434), powerIntervalFromScaled (115485529722538229/125000000000000000:ℚ) (8909345382433,8910822903247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6317873979069,6331135286124), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (88219296023914119/1000000000000000000:ℚ) (289652419300,291129204772), powerIntervalFromScaled (93094554695625729/125000000000000000:ℚ) (6505867491586,6509884621748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6816645239409,6828583803731), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86859913941375729/125000000000000000:ℚ) (5880181745184,5884666900700)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441273444786439943/500000000000000000:ℚ) (8333872771384,8336054075732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (318410325080689943/500000000000000000:ℚ) (5177459880812,5182356036139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (581221784919002759/1000000000000000000:ℚ) (4531498395366,4536651703840)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381)⟩,⟨powerIntervalFromScaled (30183673000398609/1000000000000000000:ℚ) (60592634234,61038533462), powerIntervalFromScaled (593519143594206819/1000000000000000000:ℚ) (4672030928719,4677138935056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20437428431510,20504549067523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (322180715913801391/1000000000000000000:ℚ) (1916271896443,1920823502899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23791070911742,23885847826117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (660310591773201391/1000000000000000000:ℚ) (5458382689245,5463129996149)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280695107010412769/500000000000000000:ℚ) (4307732318103,4312944765093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20437428431510,20504549067523), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118259805061032311/250000000000000000:ℚ) (3355578494891,3360844045398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23791070911742,23885847826117), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (61863545586987231/500000000000000000:ℚ) (474421381231,476502484428), powerIntervalFromScaled (224746639492707311/250000000000000000:ℚ) (8561287247062,8563197031238)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T30Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T30Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2969429480906,2985938797061)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (49037531/100380750:ℚ) (2082778899642,2097753177767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (322836769/535364000:ℚ) (3303171200440,3319920966580)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2969429480906,2985938797061), powerIntervalFromScaled (19124323/30232320:ℚ) (3668098264851,3684934864008)⟩,⟨powerIntervalFromScaled (78441031040860057/500000000000000000:ℚ) (670764717935,673372159111), powerIntervalFromScaled (427875160719397333/1000000000000000000:ℚ) (2898654594299,2903813418749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2082778899642,2097753177767), powerIntervalFromScaled (120138137/214145600:ℚ) (2819993486231,2836340640455)⟩,⟨powerIntervalFromScaled (120870742218510057/500000000000000000:ℚ) (1260331397351,1264085306100), powerIntervalFromScaled (516540218845797333/1000000000000000000:ℚ) (3815052666270,3820335177094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3303171200440,3319920966580), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4235517012213,4252164467553)⟩,⟨powerIntervalFromScaled (50079550863610057/500000000000000000:ℚ) (348571224004,350255268864), powerIntervalFromScaled (394500988765997333/1000000000000000000:ℚ) (2574832946472,2579854255190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3668098264851,3684934864008), powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602)⟩,⟨powerIntervalFromScaled (138254376485608537/500000000000000000:ℚ) (1533246709051,1537380729936), powerIntervalFromScaled (513745297047302759/1000000000000000000:ℚ) (3784978274580,3790262216328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2819993486231,2836340640455), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (176623007189958537/500000000000000000:ℚ) (2191660427473,2196442607422), powerIntervalFromScaled (598555774909302759/1000000000000000000:ℚ) (4729977126122,4735064675484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4235517012213,4252164467553), powerIntervalFromScaled (120138137/160609200:ℚ) (5294975297381,5310370635765)⟩,⟨powerIntervalFromScaled (95941537977458537/500000000000000000:ℚ) (899817449943,902934311579), powerIntervalFromScaled (457003422311102759/1000000000000000000:ℚ) (3190944136479,3196182218404)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4868147575987,4884175919425)⟩,⟨powerIntervalFromScaled (48802321573199271/125000000000000000:ℚ) (2536057668491,2541058724639), powerIntervalFromScaled (249227295661615701/500000000000000000:ℚ) (3621777344980,3627062996913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4156779648990,4173475215515)⟩,⟨powerIntervalFromScaled (57686080372074271/125000000000000000:ℚ) (3236729743087,3241976662508), powerIntervalFromScaled (287613505921665701/500000000000000000:ℚ) (4463482126291,4468655125548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5294975297381,5310370635765), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5873157370976,5887447108467)⟩,⟨powerIntervalFromScaled (36261431710174271/125000000000000000:ℚ) (1644338882029,1648606835286), powerIntervalFromScaled (206859976328215701/500000000000000000:ℚ) (2759838980669,2764945580201)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4868147575987,4884175919425), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5086166943601,5101892377512)⟩,⟨powerIntervalFromScaled (86299385811687449/200000000000000000:ℚ) (2934514713721,2939685458483), powerIntervalFromScaled (30252419676242401/62500000000000000:ℚ) (3470001687064,3475279459530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4156779648990,4173475215515), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4407095557336,4423615201594)⟩,⟨powerIntervalFromScaled (99864929330047449/200000000000000000:ℚ) (3631002792064,3636288624542), powerIntervalFromScaled (34698469219973651/62500000000000000:ℚ) (4238346804084,4243574238844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5873157370976,5887447108467), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6174491614265,6188100580110)⟩,⟨powerIntervalFromScaled (64575221759727449/200000000000000000:ℚ) (1922308231187,1926865473488), powerIntervalFromScaled (23971108457561151/62500000000000000:ℚ) (2471123118392,2476088344580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5086166943601,5101892377512), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890)⟩,⟨powerIntervalFromScaled (109239651113821751/250000000000000000:ℚ) (2988853659624,2994041270194), powerIntervalFromScaled (15232950662025529/31250000000000000:ℚ) (3505778544506,3511059017926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4407095557336,4423615201594), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4665384521998,4681654645581)⟩,⟨powerIntervalFromScaled (125317215846546751/250000000000000000:ℚ) (3651644531159,3656930645825), powerIntervalFromScaled (8677524372051827/15625000000000000:ℚ) (4240418877888,4245645888555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6174491614265,6188100580110), powerIntervalFromScaled (878544601/1070728000:ℚ) (6484035636338,6496875531301)⟩,⟨powerIntervalFromScaled (79936693703546751/250000000000000000:ℚ) (1895191241846,1899722951340), powerIntervalFromScaled (11831936066200529/31250000000000000:ℚ) (2425058453249,2429996778851)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890), powerIntervalFromScaled (1524146347/2015488000:ℚ) (5422951640050,5438126014785)⟩,⟨powerIntervalFromScaled (90192241151098207/200000000000000000:ℚ) (3129589904060,3134814661638), powerIntervalFromScaled (119211442444880681/250000000000000000:ℚ) (3395039852321,3400310241322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4665384521998,4681654645581), powerIntervalFromScaled (18375384511/25697472000:ℚ) (4797531275764,4813648278924)⟩,⟨powerIntervalFromScaled (102681795868318207/200000000000000000:ℚ) (3781364420028,3786648510682), powerIntervalFromScaled (135311481392805681/250000000000000000:ℚ) (4084121027940,4089375895864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6484035636338,6496875531301), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6641897250741,6654318810164)⟩,⟨powerIntervalFromScaled (65868385243518207/200000000000000000:ℚ) (1978719286867,1983327891972), powerIntervalFromScaled (89845203534305681/250000000000000000:ℚ) (2247403142011,2252225725411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524146347/2015488000:ℚ) (5422951640050,5438126014785), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5537824398533,5552788699922)⟩,⟨powerIntervalFromScaled (451272106508219711/1000000000000000000:ℚ) (3132737719832,3137963202781), powerIntervalFromScaled (476611779463257037/1000000000000000000:ℚ) (3392609962579,3397880072753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18375384511/25697472000:ℚ) (4797531275764,4813648278924), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4931686040941,4947630616404)⟩,⟨powerIntervalFromScaled (511787914860019711/1000000000000000000:ℚ) (3763960736137,3769245474368), powerIntervalFromScaled (539153815891857037/1000000000000000000:ℚ) (4061113308403,4066371559676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6641897250741,6654318810164), powerIntervalFromScaled (431016251/513949440:ℚ) (6801824355083,6813804682723)⟩,⟨powerIntervalFromScaled (325170508228119711/1000000000000000000:ℚ) (1942266971189,1946842654544), powerIntervalFromScaled (354717218394157037/1000000000000000000:ℚ) (2204988086293,2209780109796)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5537824398533,5552788699922), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5654006734797,5668747521467)⟩,⟨powerIntervalFromScaled (450864337332733409/1000000000000000000:ℚ) (3128609331567,3133833862258), powerIntervalFromScaled (475661342021251489/1000000000000000000:ℚ) (3382745701186,3388014653759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4931686040941,4947630616404), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5067853628031,5083606171237)⟩,⟨powerIntervalFromScaled (509378472355733409/1000000000000000000:ℚ) (3738139760304,3743425246267), powerIntervalFromScaled (536275177780451489/1000000000000000000:ℚ) (4029522739164,4034785330822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6801824355083,6813804682723), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6963821217528,6975337147461)⟩,⟨powerIntervalFromScaled (320205374733333409/1000000000000000000:ℚ) (1899157621420,1903693100206), powerIntervalFromScaled (349261346366251489/1000000000000000000:ℚ) (2155691175655,2160446206081)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5654006734797,5668747521467), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227)⟩,⟨powerIntervalFromScaled (449742372532576779/1000000000000000000:ℚ) (3117259033840,3122480906103), powerIntervalFromScaled (473999375326816351/1000000000000000000:ℚ) (3365518447751,3370785279516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5067853628031,5083606171237), powerIntervalFromScaled (190739977/256974720:ℚ) (5206038799014,5221579410557)⟩,⟨powerIntervalFromScaled (506184900799576779/1000000000000000000:ℚ) (3704001878907,3709287960031), powerIntervalFromScaled (532614686003416351/1000000000000000000:ℚ) (3989464237907,3994731821716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6963821217528,6975337147461), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7127892069038,7138920167585)⟩,⟨powerIntervalFromScaled (314450825096776779/1000000000000000000:ℚ) (1849576690363,1854064187915), powerIntervalFromScaled (343017927053716351/1000000000000000000:ℚ) (2099710379755,2104421434835)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5890309567247,5904562411944)⟩,⟨powerIntervalFromScaled (223955433322270491/500000000000000000:ℚ) (3098758600489,3103976012323), powerIntervalFromScaled (94326200417409509/200000000000000000:ℚ) (3341016729618,3346280326734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5206038799014,5221579410557), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5346246268432,5361554756449)⟩,⟨powerIntervalFromScaled (251105816097020491/500000000000000000:ℚ) (3661667141219,3666953332416), powerIntervalFromScaled (105635444636749509/200000000000000000:ℚ) (3941072094667,3946344938414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7127892069038,7138920167585), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7294041104100,7304557671710)⟩,⟨powerIntervalFromScaled (153955670333970491/500000000000000000:ℚ) (1793736178041,1798167346488), powerIntervalFromScaled (67198379236269509/200000000000000000:ℚ) (2037269282354,2041928753890)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5890309567247,5904562411944), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586)⟩,⟨powerIntervalFromScaled (27835916888496459/62500000000000000:ℚ) (3073197196661,3078408184460), powerIntervalFromScaled (468561568597427123/1000000000000000000:ℚ) (3309346176850,3314605210280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5346246268432,5361554756449), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5488480704430,5503536586945)⟩,⟨powerIntervalFromScaled (31091456080002709/62500000000000000:ℚ) (3611275368096,3616560773426), powerIntervalFromScaled (522967898478927123/1000000000000000000:ℚ) (3884500103064,3889778013426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7294041104100,7304557671710), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7462272481413,7472253554523)⟩,⟨powerIntervalFromScaled (18786975032640209/62500000000000000:ℚ) (1731875530350,1736241375770), powerIntervalFromScaled (328188414912127123/1000000000000000000:ℚ) (1968617913843,1973217493371)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6131878812593,6145588193628)⟩,⟨powerIntervalFromScaled (27633677991570377/62500000000000000:ℚ) (3040681358184,3045883732549), powerIntervalFromScaled (464796666345228227/1000000000000000000:ℚ) (3270629542015,3275882404689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5488480704430,5503536586945), powerIntervalFromScaled (19772610889/25697472000:ℚ) (5632746729765,5647529236987)⟩,⟨powerIntervalFromScaled (30746546470576627/62500000000000000:ℚ) (3552986337804,3558269573667), powerIntervalFromScaled (516992069110428227/1000000000000000000:ℚ) (3819921766050,3825204013117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7462272481413,7472253554523), powerIntervalFromScaled (267237269/302323200:ℚ) (7632590324568,7642011677428)⟩,⟨powerIntervalFromScaled (18281031217820377/62500000000000000:ℚ) (1664262774011,1668553584500), powerIntervalFromScaled (319612891412128227/1000000000000000000:ℚ) (1894033791095,1898564398404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6131878812593,6145588193628), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325)⟩,⟨powerIntervalFromScaled (219104349546708089/500000000000000000:ℚ) (3001335039611,3006526322827), powerIntervalFromScaled (460342157078785881/1000000000000000000:ℚ) (3225006787421,3230251533208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19772610889/25697472000:ℚ) (5632746729765,5647529236987), powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354)⟩,⟨powerIntervalFromScaled (242830527945258089/500000000000000000:ℚ) (3486980053508,3492259173456), powerIntervalFromScaled (510255365361585881/1000000000000000000:ℚ) (3747530581460,3752815825020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7632590324568,7642011677428), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7804998722702,7813835869167)⟩,⟨powerIntervalFromScaled (141815584454608089/500000000000000000:ℚ) (1591195928392,1595401205564), powerIntervalFromScaled (310271005881285881/1000000000000000000:ℚ) (1813823198722,1818274913703)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217)⟩,⟨powerIntervalFromScaled (421080499725831759/1000000000000000000:ℚ) (2831754218294,2836889094739), powerIntervalFromScaled (92359634786235327/200000000000000000:ℚ) (3239897026534,3245144522750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6077779908764,6091614826752)⟩,⟨powerIntervalFromScaled (463612510772331759/1000000000000000000:ℚ) (3258481849866,3263732641117), powerIntervalFromScaled (101871538326515327/200000000000000000:ℚ) (3737917305307,3743202796601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7804998722702,7813835869167), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8156103371984,8163697614441)⟩,⟨powerIntervalFromScaled (256404232003431759/1000000000000000000:ℚ) (1373377583949,1377298311500), powerIntervalFromScaled (61352542328055327/200000000000000000:ℚ) (1783983782499,1788404859078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932)⟩,⟨powerIntervalFromScaled (102384295421743289/250000000000000000:ℚ) (2719231886606,2724321334777), powerIntervalFromScaled (448430795760829659/1000000000000000000:ℚ) (3104006995289,3109225688581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6077779908764,6091614826752), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6384709435893,6397803601628)⟩,⟨powerIntervalFromScaled (111715776154343289/250000000000000000:ℚ) (3088190516419,3093405309171), powerIntervalFromScaled (491067542337129659/1000000000000000000:ℚ) (3543748521038,3549031287596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8156103371984,8163697614441), powerIntervalFromScaled (397992053/428291200:ℚ) (8515618477022,8521868789719)⟩,⟨powerIntervalFromScaled (58614146452068289/250000000000000000:ℚ) (1205314139577,1208981661650), powerIntervalFromScaled (283235196015129659/1000000000000000000:ℚ) (1587956512797,1592157887786)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829)⟩,⟨powerIntervalFromScaled (36884407591445459/100000000000000000:ℚ) (2334247245558,2339128834240), powerIntervalFromScaled (439924511633374121/1000000000000000000:ℚ) (3018492915326,3023689125623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6384709435893,6397803601628), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7023303966753,7034645048894)⟩,⟨powerIntervalFromScaled (39489411470795459/100000000000000000:ℚ) (2578576659266,2583599878739), powerIntervalFromScaled (477349823346074121/1000000000000000000:ℚ) (3400276092034,3405547073401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8515618477022,8521868789719), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9260005701688,9263257017587)⟩,⟨powerIntervalFromScaled (17203291783865459/100000000000000000:ℚ) (767316706910,770150738161), powerIntervalFromScaled (264258919233174121/1000000000000000000:ℚ) (1435177584832,1439183776526)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (199615033252412769/500000000000000000:ℚ) (2619980882288,2625024715840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7023303966753,7034645048894), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (212679801662462769/500000000000000000:ℚ) (2873829116727,2878979316093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9260005701688,9263257017587), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (119004964447569/3906250000000000:ℚ) (61419004214,61869781240), powerIntervalFromScaled (100844714915712769/500000000000000000:ℚ) (967677068211,970927617063)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286)⟩,⟨powerIntervalFromScaled (191630744857/5000000000000:ℚ) (85846448246,86434939231), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3171855601159/10000000000000:ℚ) (1873087606498,1877598091466)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11564486984799,11572200301943)⟩,⟨powerIntervalFromScaled (24629931467614119/1000000000000000000:ℚ) (45040405056,45391184451), powerIntervalFromScaled (64037362312029509/500000000000000000:ℚ) (498933869136,501086250244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260), powerIntervalFromScaled (473147337/428291200:ℚ) (12425126035886,12437508061324)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61900844470485881/1000000000000000000:ℚ) (172754332229,173764017687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15405464816950,15436033061298)⟩,⟨powerIntervalFromScaled (112718317574420491/500000000000000000:ℚ) (1138273796447,1141831153103), powerIntervalFromScaled (361753344467885881/1000000000000000000:ℚ) (2269078426528,2273916181404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11564486984799,11572200301943), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20831498857221793/200000000000000000:ℚ) (369053940060,370806538560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12425126035886,12437508061324), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13331126449415,13348720247959)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118892073602416351/1000000000000000000:ℚ) (447621680583,449622763485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15405464816950,15436033061298), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16421461131112,16458866559451)⟩,⟨powerIntervalFromScaled (55988057785798207/200000000000000000:ℚ) (1561081887063,1565250520827), powerIntervalFromScaled (429906704751616351/1000000000000000000:ℚ) (2918752395137,2923917978314)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12618490397355,12631959897665)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14945784053503249/250000000000000000:ℚ) (164201174991,165172913236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13331126449415,13348720247959), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13797093429108,13817479621491)⟩,⟨powerIntervalFromScaled (11791743221446751/250000000000000000:ℚ) (116202392818,116948123577), powerIntervalFromScaled (3826221177938029/31250000000000000:ℚ) (467234336533,469294199401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16421461131112,16458866559451), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16942652380311,16983679033950)⟩,⟨powerIntervalFromScaled (89050110263871751/250000000000000000:ℚ) (2218450314531,2223252163463), powerIntervalFromScaled (3430148585468101/7812500000000000:ℚ) (3009834269978,3015028011405)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12618490397355,12631959897665), powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10368958690972551/200000000000000000:ℚ) (133389103720,134218543735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13797093429108,13817479621491), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14271737807058,14295043060775)⟩,⟨powerIntervalFromScaled (13203101944087449/200000000000000000:ℚ) (189757601871,190840938217), powerIntervalFromScaled (9061111156004901/62500000000000000:ℚ) (597829485443,600252616871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16942652380311,16983679033950), powerIntervalFromScaled (331943657/256974720:ℚ) (17472669435567,17517454588648)⟩,⟨powerIntervalFromScaled (76114280968147449/200000000000000000:ℚ) (2443293689556,2448242813085), powerIntervalFromScaled (29201183205211151/62500000000000000:ℚ) (3295522638929,3300779544192)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13164194742169,13180806322472)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30391004548500433/1000000000000000000:ℚ) (61200722458,61650212606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14271737807058,14295043060775), powerIntervalFromScaled (10161559929/8565824000:ℚ) (14512321616259,14537134440460)⟩,⟨powerIntervalFromScaled (98692420658399567/1000000000000000000:ℚ) (341150565323,342809351202), powerIntervalFromScaled (70775463220265701/500000000000000000:ℚ) (577328685141,579697767196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17472669435567,17517454588648), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17740994674629,17787711061904)⟩,⟨powerIntervalFromScaled (418785583509299567/1000000000000000000:ℚ) (2809269671520,2814395992166), powerIntervalFromScaled (233304294292465701/500000000000000000:ℚ) (3289244685708,3294500596989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13164194742169,13180806322472), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13731786093350539/500000000000000000:ℚ) (52794723909,53193760032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10161559929/8565824000:ℚ) (14512321616259,14537134440460), powerIntervalFromScaled (614351017/513949440:ℚ) (14755083851702,14781436558439)⟩,⟨powerIntervalFromScaled (53674557611149461/500000000000000000:ℚ) (385665340801,387472328598), powerIntervalFromScaled (151245460277819179/1000000000000000000:ℚ) (635901496387,638422342783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17740994674629,17787711061904), powerIntervalFromScaled (5610017971/4282912000:ℚ) (18011534773811,18060217319910)⟩,⟨powerIntervalFromScaled (215108210529649461/500000000000000000:ℚ) (2921820212359,2926986809696), powerIntervalFromScaled (479123536424919179/1000000000000000000:ℚ) (3418722046271,3423995022264)⟩⟩])

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13534954385846,13553760565370)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3126858779881367/125000000000000000:ℚ) (46070912211,46428209152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14755083851702,14781436558439), powerIntervalFromScaled (30950421913/25697472000:ℚ) (15000027499434,15027952613526)⟩,⟨powerIntervalFromScaled (14450716635931133/125000000000000000:ℚ) (429688168878,431634422062), powerIntervalFromScaled (40136022176489257/250000000000000000:ℚ) (693726115224,696389155342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (18011534773811,18060217319910), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18284292502603,18334976332215)⟩,⟨powerIntervalFromScaled (55156353162293633/125000000000000000:ℚ) (3031776916683,3036976845380), powerIntervalFromScaled (122811615143714257/250000000000000000:ℚ) (3545632097226,3550914962278)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944), powerIntervalFromScaled (63/128:ℚ) (2117219911947,2132282113988)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13534954385846,13553760565370), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13628515727084,13647883171296)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3662470781928193/250000000000000000:ℚ) (21109292755,21296856848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (15000027499434,15027952613526), powerIntervalFromScaled (62133714889/51394944000:ℚ) (15123318280980,15152041861751)⟩,⟨powerIntervalFromScaled (32964357057771807/250000000000000000:ℚ) (520574461146,522788324557), powerIntervalFromScaled (156978747667404423/1000000000000000000:ℚ) (671367819781,673976735615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18284292502603,18334976332215), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18421503839279,18473201544670)⟩,⟨powerIntervalFromScaled (115070982136996807/250000000000000000:ℚ) (3224411750734,3229656384560), powerIntervalFromScaled (489094715959304423/1000000000000000000:ℚ) (3523000316942,3528281903244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2117219911947,2132282113988), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13628515727084,13647883171296), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1711532845438229/125000000000000000:ℚ) (19127021518,19299704972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62133714889/51394944000:ℚ) (15123318280980,15152041861751), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (16973499078261771/125000000000000000:ℚ) (543364615795,545641827652), powerIntervalFromScaled (161221806244448757/1000000000000000000:ℚ) (698002069371,700675341396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18421503839279,18473201544670), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (58200818556999271/125000000000000000:ℚ) (3278945920702,3284200164105), powerIntervalFromScaled (494752332926948757/1000000000000000000:ℚ) (3582603876051,3587888384452)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (65/128:ℚ) (2267203051940,2282618767352)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13816685516822,13837190726837)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1607003995664711/125000000000000000:ℚ) (17447162562,17607003748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (12519891403/10278988800:ℚ) (15371539605571,15401884777505)⟩,⟨powerIntervalFromScaled (17452114615497789/125000000000000000:ℚ) (565858427361,568196813693), powerIntervalFromScaled (165363601282902759/1000000000000000000:ℚ) (724312740514,727048150038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18697593171060,18751345220084)⟩,⟨powerIntervalFromScaled (58853553213397789/125000000000000000:ℚ) (3332726554286,3337988998623), powerIntervalFromScaled (500309645540802759/1000000000000000000:ℚ) (3641455921487,3646741917866)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2267203051940,2282618767352), powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094)⟩ ![
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13816685516822,13837190726837), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13911294360660,13932376099835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6070803860836643/500000000000000000:ℚ) (16051063421,16200054295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12519891403/10278988800:ℚ) (15371539605571,15401884777505), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15496470883675,15527639232618)⟩,⟨powerIntervalFromScaled (71671900576613357/500000000000000000:ℚ) (588026324120,590423738437), powerIntervalFromScaled (8470185114878907/50000000000000000:ℚ) (750270385964,753065750739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18697593171060,18751345220084), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18836471848834,18891264415150)⟩,⟨powerIntervalFromScaled (237974578851063357/500000000000000000:ℚ) (3385731887034,3391001194400), powerIntervalFromScaled (25288311027538907/50000000000000000:ℚ) (3699533677896,3704819803572)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094), powerIntervalFromScaled (67/128:ℚ) (2422780024947,2438514464626)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13911294360660,13932376099835), powerIntervalFromScaled (239938839227/205579776000:ℚ) (14006252766524,14027916151013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5774700797704697/500000000000000000:ℚ) (14921940388,15062027899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15496470883675,15527639232618), powerIntervalFromScaled (21021733047/17131648000:ℚ) (15621949727157,15653949542299)⟩,⟨powerIntervalFromScaled (73484125353045303/500000000000000000:ℚ) (609840085521,612294409848), powerIntervalFromScaled (173341684593756673/1000000000000000000:ℚ) (775846766666,778699941440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18836471848834,18891264415150), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18975906988056,19031749001516)⟩,⟨powerIntervalFromScaled (240484173610995303/500000000000000000:ℚ) (3437940650462,3443215552609), powerIntervalFromScaled (511121630515456673/1000000000000000000:ℚ) (3756814858666,3762099829359)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2422780024947,2438514464626), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (14006252766524,14027916151013), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11476628439151757/1000000000000000000:ℚ) (14784985087,14923984449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21021733047/17131648000:ℚ) (15621949727157,15653949542299), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15747976500756,15780816097388)⟩,⟨powerIntervalFromScaled (150489876189104321/1000000000000000000:ℚ) (631272758660,633781904285), powerIntervalFromScaled (177177129105551757/1000000000000000000:ℚ) (801014784458,803923661307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18975906988056,19031749001516), powerIntervalFromScaled (1017399767/755808000:ℚ) (19115898927692,19172799342724)⟩,⟨powerIntervalFromScaled (485885602279004321/1000000000000000000:ℚ) (3489332062254,3494611359493), powerIntervalFromScaled (516375453639151757/1000000000000000000:ℚ) (3813277656478,3818560261235)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (69/128:ℚ) (2583983137277,2599999616876)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14197219049447,14220061128789)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12091806362533969/1000000000000000000:ℚ) (15955116648,16103355549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15747976500756,15780816097388), powerIntervalFromScaled (63530941267/51394944000:ℚ) (15874551568109,15908239287556)⟩,⟨powerIntervalFromScaled (38477073320027589/250000000000000000:ℚ) (652298584494,654860492471), powerIntervalFromScaled (180909622239233969/1000000000000000000:ℚ) (825748422033,828710930508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19115898927692,19172799342724), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19256448005769,19314415801326)⟩,⟨powerIntervalFromScaled (122675133993427589/250000000000000000:ℚ) (3539885817073,3545168377147), powerIntervalFromScaled (521527273616233969/1000000000000000000:ℚ) (3868900734422,3874179834532)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2583983137277,2599999616876), powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836)⟩ ![
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14197219049447,14220061128789), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14293227317813,14316666474505)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12583453042909987/1000000000000000000:ℚ) (16910185821,17065873560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63530941267/51394944000:ℚ) (15874551568109,15908239287556), powerIntervalFromScaled (125027083/100774400:ℚ) (16001675291757,16036219501313)⟩,⟨powerIntervalFromScaled (39305780647783529/250000000000000000:ℚ) (672892932419,675505573863), powerIntervalFromScaled (184538755723709987/1000000000000000000:ℚ) (850022689227,853036796339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19256448005769,19314415801326), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19397554559381,19456598738885)⟩,⟨powerIntervalFromScaled (123853191589283529/250000000000000000:ℚ) (3589582077919,3594866834857), powerIntervalFromScaled (526576679480909987/1000000000000000000:ℚ) (3923663217641,3928937745510)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836), powerIntervalFromScaled (71/128:ℚ) (2750843923107,2767103899467)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14293227317813,14316666474505), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14389585930826,14413627336643)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6475573765290211/500000000000000000:ℚ) (17635777219,17797071601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (16001675291757,16036219501313), powerIntervalFromScaled (63996683393/51394944000:ℚ) (16129348033154,16164757126021)⟩,⟨powerIntervalFromScaled (160433989536705877/1000000000000000000:ℚ) (693032242096,695693618278), powerIntervalFromScaled (94032063234190211/500000000000000000:ℚ) (873813574858,876877284911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19397554559381,19456598738885), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19539218924698,19599348515983)⟩,⟨powerIntervalFromScaled (500021916299105877/1000000000000000000:ℚ) (3638401468014,3643687420961), powerIntervalFromScaled (265761632732290211/500000000000000000:ℚ) (3977544685476,3982813643495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2750843923107,2767103899467), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14389585930826,14413627336643), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13194473980446717/1000000000000000000:ℚ) (18121185812,18286206715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63996683393/51394944000:ℚ) (16129348033154,16164757126021), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16257570152673,16293852547893)⟩,⟨powerIntervalFromScaled (163540524207895661/1000000000000000000:ℚ) (712693971558,715402113844), powerIntervalFromScaled (191485336424446717/1000000000000000000:ℚ) (897098003410,900209357706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19539218924698,19599348515983), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19681441436970,19742665492227)⟩,⟨powerIntervalFromScaled (504527613362295661/1000000000000000000:ℚ) (3686325063190,3691611275221), powerIntervalFromScaled (536366630857846717/1000000000000000000:ℚ) (4030525164077,4035787623455)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14583354967970,14608616442667)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1331302152003311/100000000000000000:ℚ) (18359171198,18526012230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16257570152673,16293852547893), powerIntervalFromScaled (21487475173/17131648000:ℚ) (16386342009611,16423506152009)⟩,⟨powerIntervalFromScaled (4163559031266791/25000000000000000:ℚ) (731856550816,734609520455), powerIntervalFromScaled (19480199245423311/100000000000000000:ℚ) (919853796024,923010872447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19681441436970,19742665492227), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19824222430529,19886550026255)⟩,⟨powerIntervalFromScaled (12723237242009291/25000000000000000:ℚ) (3733334384730,3738619981636), powerIntervalFromScaled (54110637987883311/100000000000000000:ℚ) (4082585119450,4087840219041)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14583354967970,14608616442667), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14680765779466,14706645101500)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (415824503817427/31250000000000000:ℚ) (18345820768,18512559814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21487475173/17131648000:ℚ) (16386342009611,16423506152009), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16515663962201,16553718322318)⟩,⟨powerIntervalFromScaled (84719569874672957/500000000000000000:ℚ) (750499340291,753295228072), powerIntervalFromScaled (6187928318873677/31250000000000000:ℚ) (942059635283,945260547779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19824222430529,19886550026255), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19967562238801,20031002475741)⟩,⟨powerIntervalFromScaled (256613590920572957/500000000000000000:ℚ) (3779411392645,3784695561709), powerIntervalFromScaled (2131805162290069/3906250000000000:ℚ) (4133705450922,4138952396021)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14680765779466,14706645101500), powerIntervalFromScaled (49183886951/41115955200:ℚ) (14778527710347,14805030106655)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13174160482965133/1000000000000000000:ℚ) (18080504360,18245213678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16515663962201,16553718322318), powerIntervalFromScaled (12985633529/10278988800:ℚ) (16645536367615,16684489441649)⟩,⟨powerIntervalFromScaled (86115251557671909/500000000000000000:ℚ) (768602593507,771439519298), powerIntervalFromScaled (201120093982365133/1000000000000000000:ℚ) (963695033380,966937931345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19967562238801,20031002475741), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20111461194306,20176023197401)⟩,⟨powerIntervalFromScaled (258710165387671909/500000000000000000:ℚ) (3824538479377,3829820468127), powerIntervalFromScaled (550273469557565133/1000000000000000000:ℚ) (4183867484998,4189105546120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (49183886951/41115955200:ℚ) (14778527710347,14805030106655), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12915953904257819/1000000000000000000:ℚ) (17565913757,17726670213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12985633529/10278988800:ℚ) (16645536367615,16684489441649), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16775959581974,16815819891714)⟩,⟨powerIntervalFromScaled (174916098978456299/1000000000000000000:ℚ) (786147423549,789023535731), powerIntervalFromScaled (204120776642957819/1000000000000000000:ℚ) (984740303315,988023370887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20111461194306,20176023197401), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20255919628668,20321612547001)⟩,⟨powerIntervalFromScaled (521508581647556299/1000000000000000000:ℚ) (3868698463868,3873977578813), powerIntervalFromScaled (554700042171657819/1000000000000000000:ℚ) (4233052969581,4238281481226)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327), powerIntervalFromScaled (82471527879/68526592000:ℚ) (14975105699671,15002869980201)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1253137218075211/100000000000000000:ℚ) (16808189485,16963085531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16775959581974,16815819891714), powerIntervalFromScaled (65393909771/51394944000:ℚ) (16906933960351,16947710053120)⟩,⟨powerIntervalFromScaled (177495579083754129/1000000000000000000:ℚ) (803115772880,806029247687), powerIntervalFromScaled (20701537947265211/100000000000000000:ℚ) (1005176532797,1008497988081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20255919628668,20321612547001), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20400937872615,20467770879356)⟩,⟨powerIntervalFromScaled (525491583753154129/1000000000000000000:ℚ) (3911874586022,3917150191369), powerIntervalFromScaled (55902146209625211/100000000000000000:ℚ) (4281244068546,4286462427944)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (82471527879/68526592000:ℚ) (14975105699671,15002869980201), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15073922141626,15102325259458)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2642845375295301/200000000000000000:ℚ) (18160772119,18326096093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65393909771/51394944000:ℚ) (16906933960351,16947710053120), powerIntervalFromScaled (32813390417/25697472000:ℚ) (17038459856782,17080160305372)⟩,⟨powerIntervalFromScaled (35993719838304699/200000000000000000:ℚ) (819490386164,822439426941), powerIntervalFromScaled (41960706416425741/200000000000000000:ℚ) (1024985560591,1028343654801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20400937872615,20467770879356), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20546516255990,20614498548346)⟩,⟨powerIntervalFromScaled (105873798083584699/200000000000000000:ℚ) (3954050501491,3959322017851), powerIntervalFromScaled (112647471275905741/200000000000000000:ℚ) (4328423356650,4333631022486)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15073922141626,15102325259458), powerIntervalFromScaled (248909732519/205579776000:ℚ) (15173090469991,15202137706780)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14118952534440879/1000000000000000000:ℚ) (20002672235,20181964001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (17038459856782,17080160305372), powerIntervalFromScaled (21953217299/17131648000:ℚ) (17170537624269,17213171026882)⟩,⟨powerIntervalFromScaled (182334818981159121/1000000000000000000:ℚ) (835254785783,838237622157), powerIntervalFromScaled (106242434151267029/500000000000000000:ℚ) (1044149955063,1047542971607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20546516255990,20614498548346), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20692655107751,20761795906912)⟩,⟨powerIntervalFromScaled (533140458901959121/1000000000000000000:ℚ) (3995210276815,4000477179886), powerIntervalFromScaled (283673678152767029/500000000000000000:ℚ) (4374573814751,4379770305874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (248909732519/205579776000:ℚ) (15173090469991,15202137706780), powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7575406734741463/500000000000000000:ℚ) (22170400764,22365818057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21953217299/17131648000:ℚ) (17170537624269,17213171026882), powerIntervalFromScaled (826156537/642436800:ℚ) (17303167614789,17346742594977)⟩,⟨powerIntervalFromScaled (92296950979158537/500000000000000000:ℚ) (850393249779,853408136770), powerIntervalFromScaled (107529513042168601/500000000000000000:ℚ) (1062652994733,1066079248230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20692655107751,20761795906912), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20839354755980,20909663307066)⟩,⟨powerIntervalFromScaled (268402825153258537/500000000000000000:ℚ) (4035338384857,4040600204097), powerIntervalFromScaled (285675548646618601/500000000000000000:ℚ) (4419678825320,4424863719442)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15472708676928,15503720096471)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27584600299438879/1000000000000000000:ℚ) (53134449902,53535560682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17303167614789,17346742594977), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17570085667749,17615569774841)⟩,⟨powerIntervalFromScaled (175471073645561121/1000000000000000000:ℚ) (789788533068,792672706643), powerIntervalFromScaled (230995086294097333/1000000000000000000:ℚ) (1179444185958,1183069849012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20839354755980,20909663307066), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21134437749818,21207109635570)⟩,⟨powerIntervalFromScaled (529089787764661121/1000000000000000000:ℚ) (3951008766754,3956280599708), powerIntervalFromScaled (590149072366997333/1000000000000000000:ℚ) (4633384075002,4638505152309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15472708676928,15503720096471), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15674217061638,15706564593402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30614310355040119/1000000000000000000:ℚ) (61857793694,62311154212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17570085667749,17615569774841), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17839216811212,17886644842114)⟩,⟨powerIntervalFromScaled (179123388727059881/1000000000000000000:ℚ) (813882306650,816819220065), powerIntervalFromScaled (117858369352537959/500000000000000000:ℚ) (1214775775046,1218458406206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21134437749818,21207109635570), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21431767844809,21506840331568)⟩,⟨powerIntervalFromScaled (535558596933959881/1000000000000000000:ℚ) (4021670950788,4026934566179), powerIntervalFromScaled (298868143825237959/500000000000000000:ℚ) (4720533673257,4725624626310)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15674217061638,15706564593402), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15877137537335,15910842632912)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34159466633826683/1000000000000000000:ℚ) (72578793079,73093950978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17839216811212,17886644842114), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18110563824738,18159970777010)⟩,⟨powerIntervalFromScaled (182340508323573317/1000000000000000000:ℚ) (835292803424,838275720780), powerIntervalFromScaled (240004194264960869/1000000000000000000:ℚ) (1247140960102,1250874478159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21431767844809,21506840331568), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21731347634551,21808858178238)⟩,⟨powerIntervalFromScaled (541595611683273317/1000000000000000000:ℚ) (4087970643107,4093224926733), powerIntervalFromScaled (604892934387760869/1000000000000000000:ℚ) (4803204085035,4808264326850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15877137537335,15910842632912), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38222705075525999/1000000000000000000:ℚ) (85508668519,86095331358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18110563824738,18159970777010), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18384129472089,18435550543012)⟩,⟨powerIntervalFromScaled (185119923664774001/1000000000000000000:ℚ) (853930455794,856952775485), powerIntervalFromScaled (121927361805123523/500000000000000000:ℚ) (1276434937698,1280213471475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21731347634551,21808858178238), powerIntervalFromScaled (9230075677/6424368000:ℚ) (22033179699091,22113165944392)⟩,⟨powerIntervalFromScaled (547198304646074001/1000000000000000000:ℚ) (4149804648818,4155048837382), powerIntervalFromScaled (305808131874123523/500000000000000000:ℚ) (4881278919195,4886308281085)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16494386479981,16532294049168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17122157488320233/250000000000000000:ℚ) (200215877438,201343409560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18384129472089,18435550543012), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18937927645537,18993483339883)⟩,⟨powerIntervalFromScaled (40444289199279767/250000000000000000:ℚ) (701512121210,704193764230), powerIntervalFromScaled (68818819704255251/250000000000000000:ℚ) (1523279836426,1527401287596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (22033179699091,22113165944392), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22643610905936,22728662239575)⟩,⟨powerIntervalFromScaled (131670544874329767/250000000000000000:ℚ) (3924809979422,3930084399762), powerIntervalFromScaled (162198292196555251/250000000000000000:ℚ) (5320059425149,5324882684896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16494386479981,16532294049168), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40282901759689943/500000000000000000:ℚ) (253737717347,255079875437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18937927645537,18993483339883), powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866)⟩,⟨powerIntervalFromScaled (81894156518110057/500000000000000000:ℚ) (714269698292,716981554417), powerIntervalFromScaled (281220728716242107/1000000000000000000:ℚ) (1571508543405,1575689958260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22643610905936,22728662239575), powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527)⟩,⟨powerIntervalFromScaled (267178319538060057/500000000000000000:ℚ) (4008511562385,4013776844148), powerIntervalFromScaled (660509175982342107/1000000000000000000:ℚ) (5460777443808,5465523391088)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17337244562068,17381062223893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47382809922482923/500000000000000000:ℚ) (321532274384,323123148058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866), powerIntervalFromScaled (1179165737/856582400:ℚ) (20072267496362,20136523491386)⟩,⟨powerIntervalFromScaled (82000169273467077/500000000000000000:ℚ) (715618869163,718333901180), powerIntervalFromScaled (285378158300101391/1000000000000000000:ℚ) (1605512631320,1609735041039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23891612671150,23987254135072)⟩,⟨powerIntervalFromScaled (270122604641517077/500000000000000000:ℚ) (4073110673753,4078367184063), powerIntervalFromScaled (670451222668701391/1000000000000000000:ℚ) (5581091051908,5585766764919)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17337244562068,17381062223893), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141)⟩,⟨powerIntervalFromScaled (3027994630964469/1000000000000000000:ℚ) (2117003911,2142878822), powerIntervalFromScaled (6944171644176817/62500000000000000:ℚ) (405514774507,407385405228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20072267496362,20136523491386), powerIntervalFromScaled (527069327/377904000:ℚ) (20652852061594,20721676850271)⟩,⟨powerIntervalFromScaled (10149721695160683/62500000000000000:ℚ) (705427119873,708118069816), powerIntervalFromScaled (287727965882035531/1000000000000000000:ℚ) (1624832942522,1629078181853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23891612671150,23987254135072), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24529223363309,24630392820315)⟩,⟨powerIntervalFromScaled (34020629037585683/62500000000000000:ℚ) (4118112907411,4123362436486), powerIntervalFromScaled (678599562886435531/1000000000000000000:ℚ) (5680310767846,5684925756254)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (193851865076306819/1000000000000000000:ℚ) (913316602584,916460627947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20652852061594,20721676850271), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21840955965049,21919363315608)⟩,⟨powerIntervalFromScaled (94712225261693181/1000000000000000000:ℚ) (321268042355,322857989800), powerIntervalFromScaled (174296325804639859/500000000000000000:ℚ) (2149673292572,2154423696880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24529223363309,24630392820315), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25831763209197,25944461795771)⟩,⟨powerIntervalFromScaled (482349355433193181/1000000000000000000:ℚ) (3452349673367,3457625918390), powerIntervalFromScaled (375551249812789859/500000000000000000:ℚ) (6586891276786,6590841300111)⟩⟩])

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19544262462075,19604430783936)⟩,⟨powerIntervalFromScaled (2251285060917689/250000000000000000:ℚ) (10379665593,10482572369), powerIntervalFromScaled (24294876097237337/100000000000000000:ℚ) (1269523347916,1273291348713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21840955965049,21919363315608), powerIntervalFromScaled (1885184137/1284873600:ℚ) (23065110971665,23153704279248)⟩,⟨powerIntervalFromScaled (7671912297072663/100000000000000000:ℚ) (236260725310,237534777961), powerIntervalFromScaled (86480552321882311/250000000000000000:ℚ) (2125693619189,2130425348536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25831763209197,25944461795771), powerIntervalFromScaled (3387186643/2141456000:ℚ) (27170857219537,27295725374104)⟩,⟨powerIntervalFromScaled (47579984738552663/100000000000000000:ℚ) (3384182638148,3389451761918), powerIntervalFromScaled (190031079693282311/250000000000000000:ℚ) (6702619225977,6706470923708)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19544262462075,19604430783936), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (150476876896362769/500000000000000000:ℚ) (1734920078448,1739289212221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (23065110971665,23153704279248), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (25565548583137231/500000000000000000:ℚ) (130719034935,131535690947), powerIntervalFromScaled (167871518261398209/500000000000000000:ℚ) (2035068531049,2039726134822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (27170857219537,27295725374104), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (230852860976737231/500000000000000000:ℚ) (3238950907270,3244198231654), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T30Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T30Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T30Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T30Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T30Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T30Pack4Fast.wy smallRowParametersB8T30Pack4Fast.wz smallRowParametersB8T30Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T31Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8654877273129/8000000000000:ℚ),(5323837273129/8000000000000:ℚ),(-68819/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1062839709340202759/1000000000000000000:ℚ) (10928322746926,10929717873778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (379754819/3212184000:ℚ) (93157817491,95168292326)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (977915781444502759/1000000000000000000:ℚ) (9679492347040,9679945124102)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057), powerIntervalFromScaled (1530954473/12848736000:ℚ) (94768301193,96805955717)⟩,⟨powerIntervalFromScaled (108644446119549271/125000000000000000:ℚ) (8150056105297,8152450382672), powerIntervalFromScaled (7781768337824351/7812500000000000:ℚ) (9942671000267,9942753083769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354)⟩,⟨powerIntervalFromScaled (102266154149086771/125000000000000000:ℚ) (7461599969489,7464737917122), powerIntervalFromScaled (30435880856825529/31250000000000000:ℚ) (9622259630113,9622791672068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (93157817491,95168292326), powerIntervalFromScaled (3002232961/12848736000:ℚ) (414189344905,420255187143)⟩,⟨powerIntervalFromScaled (104601330726724271/125000000000000000:ℚ) (7711432917268,7714311107752), powerIntervalFromScaled (30836104181119279/31250000000000000:ℚ) (9807386300918,9807660200773)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (94768301193,96805955717), powerIntervalFromScaled (1515040877/8565824000:ℚ) (225094506645,229027875378)⟩,⟨powerIntervalFromScaled (194374203939238207/200000000000000000:ℚ) (9592338993027,9592912279680), powerIntervalFromScaled (1029923218687216351/1000000000000000000:ℚ) (10438829688844,10439474384535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354), powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773)⟩,⟨powerIntervalFromScaled (181447744411338207/200000000000000000:ℚ) (8676165080127,8677934398283), powerIntervalFromScaled (979468320149416351/1000000000000000000:ℚ) (9701916820446,9702338408092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (414189344905,420255187143), powerIntervalFromScaled (7487679607/25697472000:ℚ) (671677042459,680010997024)⟩,⟨powerIntervalFromScaled (185354541506318207/200000000000000000:ℚ) (8950006360586,8951432096338), powerIntervalFromScaled (997981114316016351/1000000000000000000:ℚ) (9970563841272,9970606046918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (225094506645,229027875378), powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249)⟩,⟨powerIntervalFromScaled (497988261107020491/500000000000000000:ℚ) (9941363102484,9941447053110), powerIntervalFromScaled (1051020587673585881/1000000000000000000:ℚ) (10751755051168,10752875769369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071)⟩,⟨powerIntervalFromScaled (459313631015920491/500000000000000000:ℚ) (8835492559374,8837063456259), powerIntervalFromScaled (986967539830485881/1000000000000000000:ℚ) (9810463060599,9810732627600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (671677042459,680010997024), powerIntervalFromScaled (747574441/2141456000:ℚ) (997815356589,1008371890316)⟩,⟨powerIntervalFromScaled (468764959403670491/500000000000000000:ℚ) (9101946552079,9103176444772), powerIntervalFromScaled (1006362334092185881/1000000000000000000:ℚ) (10092809558715,10092943635294)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249), powerIntervalFromScaled (265487967/1007744000:ℚ) (538668053069,545901481956)⟩,⟨powerIntervalFromScaled (1018183845251931759/1000000000000000000:ℚ) (10265965736108,10266353238289), powerIntervalFromScaled (209096438830255327/200000000000000000:ℚ) (10669326966854,10670321007028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1366556317281,1379032306190)⟩,⟨powerIntervalFromScaled (934870762828531759/1000000000000000000:ℚ) (9064312513792,9065591256075), powerIntervalFromScaled (193736572172355327/200000000000000000:ℚ) (9546472093343,9547108346173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (997815356589,1008371890316), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1187394392136,1199003876263)⟩,⟨powerIntervalFromScaled (952873605821231759/1000000000000000000:ℚ) (9320054700143,9320997119518), powerIntervalFromScaled (197496209650315327/200000000000000000:ℚ) (9817909637027,9818168711644)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (538668053069,545901481956), powerIntervalFromScaled (7511550001/25697472000:ℚ) (676375335749,684745790219)⟩,⟨powerIntervalFromScaled (254542221439568289/250000000000000000:ℚ) (10265746033297,10266133211248), powerIntervalFromScaled (1044978727906629659/1000000000000000000:ℚ) (10661843728912,10662826313920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1366556317281,1379032306190), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821)⟩,⟨powerIntervalFromScaled (232295237724518289/250000000000000000:ℚ) (8983951667928,8985333968622), powerIntervalFromScaled (962189901485429659/1000000000000000000:ℚ) (9453274303417,9454037523366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1187394392136,1199003876263), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1395013527814,1407616839502)⟩,⟨powerIntervalFromScaled (236470445207493289/250000000000000000:ℚ) (9220465588140,9221540187562), powerIntervalFromScaled (980106093999929659/1000000000000000000:ℚ) (9711133390645,9711542137726)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (676375335749,684745790219), powerIntervalFromScaled (16506313687/51394944000:ℚ) (831262208056,840757479424)⟩,⟨powerIntervalFromScaled (101428287165495459/100000000000000000:ℚ) (10208723990714,10209027246892), powerIntervalFromScaled (1040703597337475853/1000000000000000000:ℚ) (10598366980362,10599252701388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1770279172337,1784330746740)⟩,⟨powerIntervalFromScaled (91992554492335459/100000000000000000:ℚ) (8853713555393,8855261496479), powerIntervalFromScaled (952208201851875853/1000000000000000000:ℚ) (9310562440586,9311517524652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1395013527814,1407616839502), powerIntervalFromScaled (7463809213/17131648000:ℚ) (1620926930675,1634450694368)⟩,⟨powerIntervalFromScaled (93491355016055459/100000000000000000:ℚ) (9064917678628,9066195637168), powerIntervalFromScaled (968839778130975853/1000000000000000000:ℚ) (9548727987890,9549361151200)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (831262208056,840757479424), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243)⟩,⟨powerIntervalFromScaled (1006555570138592109/1000000000000000000:ℚ) (10095632562460,10095770736586), powerIntervalFromScaled (1032694546129774121/1000000000000000000:ℚ) (10479769700911,10480475915049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1770279172337,1784330746740), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723)⟩,⟨powerIntervalFromScaled (907149039790592109/1000000000000000000:ℚ) (8674914033255,8676684892921), powerIntervalFromScaled (938792849701674121/1000000000000000000:ℚ) (9119837505568,9121044097199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/17131648000:ℚ) (1620926930675,1634450694368), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1865374537379,1879731761584)⟩,⟨powerIntervalFromScaled (920005427704492109/1000000000000000000:ℚ) (8854835070791,8856381597174), powerIntervalFromScaled (953728073867874121/1000000000000000000:ℚ) (9332248495868,9333174625789)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243), powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616)⟩,⟨powerIntervalFromScaled (905056453961111/976562500000000:ℚ) (8950078223403,8951503867397), powerIntervalFromScaled (513663042909612769/500000000000000000:ℚ) (10400508631890,10401095954003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (464166932034362769/500000000000000000:ℚ) (8972006979330,8973404584979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1865374537379,1879731761584), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (470576273131162769/500000000000000000:ℚ) (9153295068124,9154457949848)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3043541802027,3060118678687)⟩,⟨powerIntervalFromScaled (8216781321313/10000000000000:ℚ) (7508861289005,7511951006175), powerIntervalFromScaled (29764166137516323/31250000000000000:ℚ) (9314058745929,9315009166795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952)⟩,⟨powerIntervalFromScaled (217121337439/312500000000:ℚ) (5879058093460,5883544006447), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4513382348966,4529807452885)⟩,⟨powerIntervalFromScaled (1349418509423/2000000000000:ℚ) (5632871154323,5637515489782), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3043541802027,3060118678687), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949)⟩,⟨powerIntervalFromScaled (685258380669725879/1000000000000000000:ℚ) (5761800122784,5766363375832), powerIntervalFromScaled (878251826349768241/1000000000000000000:ℚ) (8274775993322,8277026408641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952), powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725)⟩,⟨powerIntervalFromScaled (554160587292125879/1000000000000000000:ℚ) (4227049195284,4232278916731), powerIntervalFromScaled (751363687730368241/1000000000000000000:ℚ) (6590232765069,6594179990029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4513382348966,4529807452885), powerIntervalFromScaled (306420629/377904000:ℚ) (6317873979069,6331135286124)⟩,⟨powerIntervalFromScaled (506445704452225879/1000000000000000000:ℚ) (3706786060911,3712072110360), powerIntervalFromScaled (731267771655868241/1000000000000000000:ℚ) (6334701773511,6338855887174)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6333735458711,6346957389750)⟩,⟨powerIntervalFromScaled (547154222686914119/1000000000000000000:ℚ) (4149317000872,4154561274251), powerIntervalFromScaled (161589319014881793/200000000000000000:ℚ) (7326518227525,7329791649876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556)⟩,⟨powerIntervalFromScaled (418792203706314119/1000000000000000000:ℚ) (2809334452099,2814460797765), powerIntervalFromScaled (135328733440821793/200000000000000000:ℚ) (5656444336094,5661074160097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6317873979069,6331135286124), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8455993503225,8462471560500)⟩,⟨powerIntervalFromScaled (335602805611914119/1000000000000000000:ℚ) (2033828750561,2038485300634), powerIntervalFromScaled (125763758971821793/200000000000000000:ℚ) (5082835153457,5087776578166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6333735458711,6346957389750), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651)⟩,⟨powerIntervalFromScaled (12850331062186971/31250000000000000:ℚ) (2735454955530,2740551359664), powerIntervalFromScaled (92896286200100729/125000000000000000:ℚ) (6485665555331,6489699192680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (4576124365098173/15625000000000000:ℚ) (1667379963507,1671674318996), powerIntervalFromScaled (76804004719825729/125000000000000000:ℚ) (4914094566929,4919110412987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8455993503225,8462471560500), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (2588722169016923/15625000000000000:ℚ) (726323819646,729063921468), powerIntervalFromScaled (66368060643675729/125000000000000000:ℚ) (3971228299407,3976497964864)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10953099720855,10957674720785)⟩,⟨powerIntervalFromScaled (279057404389097241/1000000000000000000:ℚ) (1553905260068,1558065038525), powerIntervalFromScaled (342501149261991463/500000000000000000:ℚ) (5758659494545,5763224772285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339)⟩,⟨powerIntervalFromScaled (177798607233697241/1000000000000000000:ℚ) (805116621290,808034467550), powerIntervalFromScaled (283087134759641463/500000000000000000:ℚ) (4361385740037,4366585496127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13746470812068,13766550078076)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (219638029556241463/500000000000000000:ℚ) (3012004869310,3017199233004)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10953099720855,10957674720785), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266)⟩,⟨powerIntervalFromScaled (151485545763402667/1000000000000000000:ℚ) (637374494108,639899053836), powerIntervalFromScaled (317347239715989943/500000000000000000:ℚ) (5152263656214,5157172110009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339), powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709)⟩,⟨powerIntervalFromScaled (75729232319102667/1000000000000000000:ℚ) (231827134589,233083619030), powerIntervalFromScaled (266980381744339943/500000000000000000:ℚ) (4004180370074,4009446186739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13746470812068,13766550078076), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (177678685155339943/500000000000000000:ℚ) (2210795159756,2215591436004)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381)⟩,⟨powerIntervalFromScaled (30183673000398609/1000000000000000000:ℚ) (60592634234,61038533462), powerIntervalFromScaled (593519143594206819/1000000000000000000:ℚ) (4672030928719,4677138935056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518228618589106819/1000000000000000000:ℚ) (3833256697594,3838538176723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20437428431510,20504549067523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (322180715913801391/1000000000000000000:ℚ) (1916271896443,1920823502899)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18658465321990,18711925073642)⟩,⟨powerIntervalFromScaled (24563927818267689/250000000000000000:ℚ) (338950760728,340602014287), powerIntervalFromScaled (41338668755477337/100000000000000000:ℚ) (2756596648647,2761701910402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516)⟩,⟨powerIntervalFromScaled (19038708496417689/250000000000000000:ℚ) (233730111588,234994151459), powerIntervalFromScaled (37160565843897337/100000000000000000:ℚ) (2359784654796,2364682703386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20437428431510,20504549067523), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22335667020687,22418153528015)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68091783541057311/250000000000000000:ℚ) (1499862176202,1503953724166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18658465321990,18711925073642), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (194766733900612769/500000000000000000:ℚ) (2527675275861,2532671842310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (183798475310762769/500000000000000000:ℚ) (2322743278619,2327617321633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22335667020687,22418153528015), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (167871518261398209/500000000000000000:ℚ) (2035068531049,2039726134822)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T31Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T31Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2969429480906,2985938797061)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (49037531/100380750:ℚ) (2082778899642,2097753177767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2969429480906,2985938797061), powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602)⟩,⟨powerIntervalFromScaled (39482080961160057/500000000000000000:ℚ) (246413211713,247727045598), powerIntervalFromScaled (583612175441802759/1000000000000000000:ℚ) (4558709651874,4563854670986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (143004119000610057/500000000000000000:ℚ) (1610686065064,1614914620510), powerIntervalFromScaled (764514982534702759/1000000000000000000:ℚ) (6759169552081,6762972157349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2082778899642,2097753177767), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (77850711665510057/500000000000000000:ℚ) (663413940213,666003344890), powerIntervalFromScaled (672277233568202759/1000000000000000000:ℚ) (5603277970249,5607940322538)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4868147575987,4884175919425)⟩,⟨powerIntervalFromScaled (48802321573199271/125000000000000000:ℚ) (2536057668491,2541058724639), powerIntervalFromScaled (249227295661615701/500000000000000000:ℚ) (3621777344980,3627062996913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (713423611/1284873600:ℚ) (2756936027636,2773204000766)⟩,⟨powerIntervalFromScaled (75189470556436771/125000000000000000:ℚ) (4764136278726,4769211290544), powerIntervalFromScaled (352707464455615701/500000000000000000:ℚ) (6010683250018,6015078351805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4156779648990,4173475215515)⟩,⟨powerIntervalFromScaled (57686080372074271/125000000000000000:ℚ) (3236729743087,3241976662508), powerIntervalFromScaled (287613505921665701/500000000000000000:ℚ) (4463482126291,4468655125548)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4868147575987,4884175919425), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890)⟩,⟨powerIntervalFromScaled (81842088664127449/200000000000000000:ℚ) (2716067830487,2721155905829), powerIntervalFromScaled (15914261185819279/31250000000000000:ℚ) (3736832600734,3742118117754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2756936027636,2773204000766), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (124674507374167449/200000000000000000:ℚ) (5018746018081,5023716670349), powerIntervalFromScaled (11255898637208077/15625000000000000:ℚ) (6197560365563,6201819452909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4156779648990,4173475215515), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4665384521998,4681654645581)⟩,⟨powerIntervalFromScaled (94704140450307449/200000000000000000:ℚ) (3360561855299,3365828053438), powerIntervalFromScaled (2267160744710613/3906250000000000:ℚ) (4522077517025,4527233640790)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5537824398533,5552788699922)⟩,⟨powerIntervalFromScaled (87898987448358207/200000000000000000:ℚ) (3014194348161,3019389337258), powerIntervalFromScaled (487968335476757037/1000000000000000000:ℚ) (3511171375003,3516452209947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3382828723987,3399612488295)⟩,⟨powerIntervalFromScaled (130962511680898207/200000000000000000:ℚ) (5392212514251,5396996790576), powerIntervalFromScaled (702260397821657037/1000000000000000000:ℚ) (5971514599746,5975937161288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4665384521998,4681654645581), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4931686040941,4947630616404)⟩,⟨powerIntervalFromScaled (100002149118718207/200000000000000000:ℚ) (3638282899171,3643568850358), powerIntervalFromScaled (552368491268457037/1000000000000000000:ℚ) (4207123607667,4212357256424)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5537824398533,5552788699922), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227)⟩,⟨powerIntervalFromScaled (439138620156733409/1000000000000000000:ℚ) (3010630297478,3015824267370), powerIntervalFromScaled (485617608953216351/1000000000000000000:ℚ) (3486525026614,3491804112000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3382828723987,3399612488295), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978)⟩,⟨powerIntervalFromScaled (655357265881633409/1000000000000000000:ℚ) (5398756868543,5403537540218), powerIntervalFromScaled (701117176407816351/1000000000000000000:ℚ) (5957339534568,5961771943022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4931686040941,4947630616404), powerIntervalFromScaled (190739977/256974720:ℚ) (5206038799014,5221579410557)⟩,⟨powerIntervalFromScaled (495581148423733409/1000000000000000000:ℚ) (3591361901712,3596646718921), powerIntervalFromScaled (546231444712416351/1000000000000000000:ℚ) (4139113090574,4144359119789)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586)⟩,⟨powerIntervalFromScaled (217962411040170491/500000000000000000:ℚ) (2978544380919,2983728901541), powerIntervalFromScaled (480442424324027123/1000000000000000000:ℚ) (3432458314687,3437732683142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978), powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995)⟩,⟨powerIntervalFromScaled (326393833119720491/500000000000000000:ℚ) (5367906473474,5372704037744), powerIntervalFromScaled (696894110512527123/1000000000000000000:ℚ) (5905068730140,5909537030081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5206038799014,5221579410557), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5488480704430,5503536586945)⟩,⟨powerIntervalFromScaled (244006724572220491/500000000000000000:ℚ) (3511644905939,3516925772060), powerIntervalFromScaled (536988645420727123/1000000000000000000:ℚ) (4037345198080,4042606747987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325)⟩,⟨powerIntervalFromScaled (26868225655964127/62500000000000000:ℚ) (2918602908669,2923768442310), powerIntervalFromScaled (472486565129885881/1000000000000000000:ℚ) (3349861357116,3355126151539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (40446223294426627/62500000000000000:ℚ) (5300291722149,5305125417853), powerIntervalFromScaled (689632515455685881/1000000000000000000:ℚ) (5815528193783,5820056430193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5488480704430,5503536586945), powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354)⟩,⟨powerIntervalFromScaled (29833997955782877/62500000000000000:ℚ) (3400215243257,3405486217806), powerIntervalFromScaled (524681967895085881/1000000000000000000:ℚ) (3903086075940,3908362451376)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217)⟩,⟨powerIntervalFromScaled (421080499725831759/1000000000000000000:ℚ) (2831754218294,2836889094739), powerIntervalFromScaled (92359634786235327/200000000000000000:ℚ) (3239897026534,3245144522750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935)⟩,⟨powerIntervalFromScaled (638452310254031759/1000000000000000000:ℚ) (5196822091753,5201708676613), powerIntervalFromScaled (135875627576795327/200000000000000000:ℚ) (5689819964864,5694429002143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6077779908764,6091614826752)⟩,⟨powerIntervalFromScaled (463612510772331759/1000000000000000000:ℚ) (3258481849866,3263732641117), powerIntervalFromScaled (101871538326515327/200000000000000000:ℚ) (3737917305307,3743202796601)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932)⟩,⟨powerIntervalFromScaled (102384295421743289/250000000000000000:ℚ) (2719231886606,2724321334777), powerIntervalFromScaled (448430795760829659/1000000000000000000:ℚ) (3104006995289,3109225688581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969)⟩,⟨powerIntervalFromScaled (156692360670818289/250000000000000000:ℚ) (5058689287149,5063641860434), powerIntervalFromScaled (666182195100829659/1000000000000000000:ℚ) (5529328454284,5534034845175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6077779908764,6091614826752), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6384709435893,6397803601628)⟩,⟨powerIntervalFromScaled (111715776154343289/250000000000000000:ℚ) (3088190516419,3093405309171), powerIntervalFromScaled (491067542337129659/1000000000000000000:ℚ) (3543748521038,3549031287596)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7019107375751,7030460869076)⟩,⟨powerIntervalFromScaled (39531253268975459/100000000000000000:ℚ) (2582563105052,2587588350582), powerIntervalFromScaled (432444875610375853/1000000000000000000:ℚ) (2943923459769,2949097227549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4846131945814,4862188434551)⟩,⟨powerIntervalFromScaled (61213977614225459/100000000000000000:ℚ) (4887374813547,4892401688596), powerIntervalFromScaled (650102868768375853/1000000000000000000:ℚ) (5335732478815,5340547389350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6384709435893,6397803601628), powerIntervalFromScaled (713423611/856582400:ℚ) (6699872624285,6712136236518)⟩,⟨powerIntervalFromScaled (42714499594555459/100000000000000000:ℚ) (2891441845145,2896598195271), powerIntervalFromScaled (469870187323075853/1000000000000000000:ℚ) (3322836962874,3328097993284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7019107375751,7030460869076), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829)⟩,⟨powerIntervalFromScaled (378464060179992109/1000000000000000000:ℚ) (2423583388928,2428520832483), powerIntervalFromScaled (413910029360274121/1000000000000000000:ℚ) (2761688771208,2766796131508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4846131945814,4862188434551), powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910)⟩,⟨powerIntervalFromScaled (594618802771892109/1000000000000000000:ℚ) (4684663278994,4689766913177), powerIntervalFromScaled (631207572353974121/1000000000000000000:ℚ) (5111025785302,5115953985645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/856582400:ℚ) (6699872624285,6712136236518), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7023303966753,7034645048894)⟩,⟨powerIntervalFromScaled (404514098973492109/1000000000000000000:ℚ) (2670717819086,2675785632979), powerIntervalFromScaled (445833504506874121/1000000000000000000:ℚ) (3077816686288,3083028857580)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7831693435916,7840438568076)⟩,⟨powerIntervalFromScaled (2590058689923263/7812500000000000:ℚ) (1997903122556,2002528664704), powerIntervalFromScaled (396628907101712827/1000000000000000000:ℚ) (2595117384318,2600148952699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5685765911658,5700443696059)⟩,⟨powerIntervalFromScaled (17047718734746177/31250000000000000:ℚ) (4131328784082,4136576128501), powerIntervalFromScaled (613296811238512827/1000000000000000000:ℚ) (4900856070162,4905877406749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7023303966753,7034645048894), powerIntervalFromScaled (1899994559/2141456000:ℚ) (7695106094180,7704317639451)⟩,⟨powerIntervalFromScaled (10785612661646177/31250000000000000:ℚ) (2118682142835,2123408338509), powerIntervalFromScaled (422758443921812827/1000000000000000000:ℚ) (2848229582606,2853370565323)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7831693435916,7840438568076), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (284308825479445347/1000000000000000000:ℚ) (1596744584425,1600956523463), powerIntervalFromScaled (172260328204312769/500000000000000000:ℚ) (2113142042774,2117863842453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5685765911658,5700443696059), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (495060192411245347/1000000000000000000:ℚ) (3585856217056,3591140843720), powerIntervalFromScaled (279556704417212769/500000000000000000:ℚ) (4282271291798,4287489426287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/2141456000:ℚ) (7695106094180,7704317639451), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (284308825479445347/1000000000000000000:ℚ) (1596744584425,1600956523463), powerIntervalFromScaled (179089695291112769/500000000000000000:ℚ) (2236451996760,2241266800934)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9603054798859,9604831038755)⟩,⟨powerIntervalFromScaled (334413792249/2000000000000:ℚ) (736120250826,738883095723), powerIntervalFromScaled (9367831871003823/31250000000000000:ℚ) (1724979945448,1729338314621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408)⟩,⟨powerIntervalFromScaled (230079020787/625000000000:ℚ) (2327625248284,2332502503449), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9912358525591,9912756964177)⟩,⟨powerIntervalFromScaled (1364143035823/10000000000000:ℚ) (547024349065,549311603871), powerIntervalFromScaled (9367831871003823/31250000000000000:ℚ) (1724979945448,1729338314621)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9603054798859,9604831038755), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286)⟩,⟨powerIntervalFromScaled (50195382036025879/1000000000000000000:ℚ) (127244191809,128044092551), powerIntervalFromScaled (222300526666568241/1000000000000000000:ℚ) (1115249172793,1118767399925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408), powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983)⟩,⟨powerIntervalFromScaled (237172506566325879/1000000000000000000:ℚ) (1225735067353,1229435066750), powerIntervalFromScaled (424000039968768241/1000000000000000000:ℚ) (2860439871429,2865585291284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9912358525591,9912756964177), powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (191370153993368241/1000000000000000000:ℚ) (896310955251,899420713429)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34333605045801793/200000000000000000:ℚ) (764943763486,767772445079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086)⟩,⟨powerIntervalFromScaled (122958809953314119/1000000000000000000:ℚ) (470130261433,472198701826), powerIntervalFromScaled (71728906291241793/200000000000000000:ℚ) (2240689825712,2245507649378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13331126449415,13348720247959)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (153022063133985881/1000000000000000000:ℚ) (646826824780,649375097090)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807), powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17506259469732551/200000000000000000:ℚ) (286363197316,287827932879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494)⟩,⟨powerIntervalFromScaled (912522631294399/7812500000000000:ℚ) (436194356231,438160623657), powerIntervalFromScaled (51015864376572551/200000000000000000:ℚ) (1363037922543,1366943965512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13331126449415,13348720247959), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14271737807058,14295043060775)⟩,⟨powerIntervalFromScaled (3883762350227449/200000000000000000:ℚ) (31842245361,32106218669), powerIntervalFromScaled (5318606925700529/31250000000000000:ℚ) (755390759765,758197797174)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22896345452350539/500000000000000000:ℚ) (111296748991,112017935415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11846896199500,11856109971589)⟩,⟨powerIntervalFromScaled (63275760223284299/500000000000000000:ℚ) (490301709411,492429192082), powerIntervalFromScaled (101035933548650539/500000000000000000:ℚ) (970354798997,973610479448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14271737807058,14295043060775), powerIntervalFromScaled (614351017/513949440:ℚ) (14755083851702,14781436558439)⟩,⟨powerIntervalFromScaled (41645367151099461/500000000000000000:ℚ) (266352978882,267743211039), powerIntervalFromScaled (82990569119215701/500000000000000000:ℚ) (728261778882,731006394815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5207006703525729/125000000000000000:ℚ) (96939985672,97587493185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11846896199500,11856109971589), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (28166593987310743/250000000000000000:ℚ) (413844886364,415741804789), powerIntervalFromScaled (23981776940238229/125000000000000000:ℚ) (899620036726,902736498966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14755083851702,14781436558439), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (12370568712286771/125000000000000000:ℚ) (342523602329,344187079238), powerIntervalFromScaled (46354351462039257/250000000000000000:ℚ) (855932902285,858959420348)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39462492716395679/1000000000000000000:ℚ) (89584414021,90193009340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191)⟩,⟨powerIntervalFromScaled (100394740748497241/1000000000000000000:ℚ) (349768110947,351456208413), powerIntervalFromScaled (183280146709495679/1000000000000000000:ℚ) (841579166798,844575440536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15747976500756,15780816097388)⟩,⟨powerIntervalFromScaled (113010456172904321/1000000000000000000:ℚ) (415689806350,417592514029), powerIntervalFromScaled (203256733271202759/1000000000000000000:ℚ) (978665691948,981937231812)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14293227317813,14316666474505)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (21752340934133969/1000000000000000000:ℚ) (37574574874,37877065230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191), powerIntervalFromScaled (28939349189/25697472000:ℚ) (12956402218138,12971804817335)⟩,⟨powerIntervalFromScaled (112733824782866031/1000000000000000000:ℚ) (414206336140,416104389705), powerIntervalFromScaled (39303074114716471/250000000000000000:ℚ) (672825344878,675437821322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15747976500756,15780816097388), powerIntervalFromScaled (125027083/100774400:ℚ) (16001675291757,16036219501313)⟩,⟨powerIntervalFromScaled (36141403963958529/250000000000000000:ℚ) (595351882430,597768536246), powerIntervalFromScaled (193707643614933969/1000000000000000000:ℚ) (912325593206,915467634223)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14293227317813,14316666474505), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11341403105790211/500000000000000000:ℚ) (39941948874,40259965227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28939349189/25697472000:ℚ) (12956402218138,12971804817335), powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885)⟩,⟨powerIntervalFromScaled (54130929472609789/500000000000000000:ℚ) (390457998779,392280485173), powerIntervalFromScaled (153754057293704339/1000000000000000000:ℚ) (651345259663,653904796716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (16001675291757,16036219501313), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16257570152673,16293852547893)⟩,⟨powerIntervalFromScaled (150773250068195661/1000000000000000000:ℚ) (633007471790,635521008220), powerIntervalFromScaled (100486834327790211/500000000000000000:ℚ) (962671744040,965912672087)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14680765779466,14706645101500)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2311588740333311/100000000000000000:ℚ) (41059232966,41384505619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13415289382587,13433382056781)⟩,⟨powerIntervalFromScaled (10421041706856689/100000000000000000:ℚ) (369327506754,371081009564), powerIntervalFromScaled (75359271543777043/500000000000000000:ℚ) (632672458708,635185147707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16257570152673,16293852547893), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16515663962201,16553718322318)⟩,⟨powerIntervalFromScaled (78280977027772957/500000000000000000:ℚ) (668769176530,671371732794), powerIntervalFromScaled (20782320948513311/100000000000000000:ℚ) (1010903419534,1014235524536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14680765779466,14706645101500), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (23048316250165133/1000000000000000000:ℚ) (40884272150,41208411437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13415289382587,13433382056781), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459)⟩,⟨powerIntervalFromScaled (100582601536634867/1000000000000000000:ℚ) (350723240543,352414567801), powerIntervalFromScaled (148108599524343701/1000000000000000000:ℚ) (616754762584,619226890218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16515663962201,16553718322318), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16775959581974,16815819891714)⟩,⟨powerIntervalFromScaled (161928858437056299/1000000000000000000:ℚ) (702471902462,705155830023), powerIntervalFromScaled (214253138988865133/1000000000000000000:ℚ) (1056849294832,1060265173430)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15073922141626,15102325259458)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4612140307035301/200000000000000000:ℚ) (40916323565,41240670557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13882833861321,13903741854162)⟩,⟨powerIntervalFromScaled (9738144042314789/100000000000000000:ℚ) (334560333463,336196492189), powerIntervalFromScaled (29185401018455301/200000000000000000:ℚ) (603547790714,605985816134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16775959581974,16815819891714), powerIntervalFromScaled (32813390417/25697472000:ℚ) (17038459856782,17080160305372)⟩,⟨powerIntervalFromScaled (33374232270764699/200000000000000000:ℚ) (733965180707,736723038650), powerIntervalFromScaled (22026040469785211/100000000000000000:ℚ) (1100350706944,1103843251185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15073922141626,15102325259458), powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12533823152991463/500000000000000000:ℚ) (46212767727,46570959222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13882833861321,13903741854162), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239)⟩,⟨powerIntervalFromScaled (47304945580882971/500000000000000000:ℚ) (320761815911,322349987975), powerIntervalFromScaled (72088237168241463/500000000000000000:ℚ) (593015636397,595426168577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (17038459856782,17080160305372), powerIntervalFromScaled (826156537/642436800:ℚ) (17303167614789,17346742594977)⟩,⟨powerIntervalFromScaled (85693062604808537/500000000000000000:ℚ) (763112114796,765936659803), powerIntervalFromScaled (112921012556017029/500000000000000000:ℚ) (1141260862932,1144823246619)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15472708676928,15503720096471)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27584600299438879/1000000000000000000:ℚ) (53134449902,53535560682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14359060178313,14382910472441)⟩,⟨powerIntervalFromScaled (92270843945902667/1000000000000000000:ℚ) (309259774256,310807293781), powerIntervalFromScaled (142859660877238879/1000000000000000000:ℚ) (585131495022,587521270369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17303167614789,17346742594977), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17570085667749,17615569774841)⟩,⟨powerIntervalFromScaled (175471073645561121/1000000000000000000:ℚ) (789788533068,792672706643), powerIntervalFromScaled (230995086294097333/1000000000000000000:ℚ) (1179444185958,1183069849012)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15472708676928,15503720096471), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15674217061638,15706564593402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30614310355040119/1000000000000000000:ℚ) (61857793694,62311154212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14359060178313,14382910472441), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207)⟩,⟨powerIntervalFromScaled (45183562442812041/500000000000000000:ℚ) (299996496540,301510829008), powerIntervalFromScaled (141979160216540119/1000000000000000000:ℚ) (579878232260,582254092393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17570085667749,17615569774841), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17839216811212,17886644842114)⟩,⟨powerIntervalFromScaled (179123388727059881/1000000000000000000:ℚ) (813882306650,816819220065), powerIntervalFromScaled (117858369352537959/500000000000000000:ℚ) (1214775775046,1218458406206)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15674217061638,15706564593402), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15877137537335,15910842632912)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34159466633826683/1000000000000000000:ℚ) (72578793079,73093950978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14843992545947,14870913844943)⟩,⟨powerIntervalFromScaled (88901498941739131/1000000000000000000:ℚ) (292925572237,294414295310), powerIntervalFromScaled (141537512351826683/1000000000000000000:ℚ) (577248879649,579617749276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17839216811212,17886644842114), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18110563824738,18159970777010)⟩,⟨powerIntervalFromScaled (182340508323573317/1000000000000000000:ℚ) (835292803424,838275720780), powerIntervalFromScaled (240004194264960869/1000000000000000000:ℚ) (1247140960102,1250874478159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15877137537335,15910842632912), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38222705075525999/1000000000000000000:ℚ) (85508668519,86095331358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14843992545947,14870913844943), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302)⟩,⟨powerIntervalFromScaled (43938336330376477/500000000000000000:ℚ) (288012910052,289483696027), powerIntervalFromScaled (141537204214325999/1000000000000000000:ℚ) (577247046463,579615911210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18110563824738,18159970777010), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18384129472089,18435550543012)⟩,⟨powerIntervalFromScaled (185119923664774001/1000000000000000000:ℚ) (853930455794,856952775485), powerIntervalFromScaled (121927361805123523/500000000000000000:ℚ) (1276434937698,1280213471475)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16287220756734,16323705764180)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42806609696215091/1000000000000000000:ℚ) (100870345527,101538310910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15337654873667,15367777584451)⟩,⟨powerIntervalFromScaled (21823824181544749/250000000000000000:ℚ) (285237636840,286698236494), powerIntervalFromScaled (141980671948715091/1000000000000000000:ℚ) (579887238816,582263122865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18384129472089,18435550543012), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18659916501433,18713387087087)⟩,⟨powerIntervalFromScaled (187459177054184909/1000000000000000000:ℚ) (869716425511,872771660340), powerIntervalFromScaled (61816413384355251/250000000000000000:ℚ) (1302562476484,1306380343699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16287220756734,16323705764180), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16494386479981,16532294049168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11978428684595233/250000000000000000:ℚ) (118895712242,119654790528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15337654873667,15367777584451), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335)⟩,⟨powerIntervalFromScaled (21789992086038787/250000000000000000:ℚ) (284592842804,286051070258), powerIntervalFromScaled (35717575761270233/250000000000000000:ℚ) (585195079632,587585022989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18659916501433,18713387087087), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18937927645537,18993483339883)⟩,⟨powerIntervalFromScaled (47338964932879767/250000000000000000:ℚ) (882582353039,885664109165), powerIntervalFromScaled (62558591152661213/250000000000000000:ℚ) (1325437683410,1329289368544)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16494386479981,16532294049168), powerIntervalFromScaled (130061674567/102789888000:ℚ) (16702970253457,16742322263349)⟩,⟨powerIntervalFromScaled (593706335457893/1000000000000000000:ℚ) (196588763,199671807), powerIntervalFromScaled (26773253344363073/500000000000000000:ℚ) (139823539439,140683472916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15840070776266,15873526991934)⟩,⟨powerIntervalFromScaled (87473233476957893/1000000000000000000:ℚ) (286086143353,287549861465), powerIntervalFromScaled (72104219169763073/500000000000000000:ℚ) (593207426245,595618461469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18937927645537,18993483339883), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19218165621954,19275842215937)⟩,⟨powerIntervalFromScaled (95403804933436927/500000000000000000:ℚ) (892470182084,895572136970), powerIntervalFromScaled (252758288923342107/1000000000000000000:ℚ) (1344983823977,1348863955256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (130061674567/102789888000:ℚ) (16702970253457,16742322263349), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665)⟩,⟨powerIntervalFromScaled (5832554921393509/1000000000000000000:ℚ) (5508374269,5568049082), powerIntervalFromScaled (29853713085889943/500000000000000000:ℚ) (163897928707,164868309957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15840070776266,15873526991934), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519)⟩,⟨powerIntervalFromScaled (88237588935993509/1000000000000000000:ℚ) (289740036163,291217141876), powerIntervalFromScaled (72998686945439943/500000000000000000:ℚ) (603972385625,606411513832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19218165621954,19275842215937), powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866)⟩,⟨powerIntervalFromScaled (95906055338960057/500000000000000000:ℚ) (899332052566,902447932059), powerIntervalFromScaled (254834907998706491/1000000000000000000:ℚ) (1361133191266,1365036516822)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665), powerIntervalFromScaled (43852274483/34263296000:ℚ) (17124397832713,17166704783727)⟩,⟨powerIntervalFromScaled (11603712465798609/1000000000000000000:ℚ) (15024409027,15165309491), powerIntervalFromScaled (66398869730424791/1000000000000000000:ℚ) (191367165270,192457356493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899)⟩,⟨powerIntervalFromScaled (89455484348598609/1000000000000000000:ℚ) (295592042371,297090451410), powerIntervalFromScaled (148239362744024791/1000000000000000000:ℚ) (617549230546,620023396535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19785332867010,19847359416563)⟩,⟨powerIntervalFromScaled (192367088661475209/1000000000000000000:ℚ) (903130257429,906253812089), powerIntervalFromScaled (256461750817801391/1000000000000000000:ℚ) (1373827019747,1377748383050)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (43852274483/34263296000:ℚ) (17124397832713,17166704783727), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17337244562068,17381062223893)⟩,⟨powerIntervalFromScaled (1790973478291831/100000000000000000:ℚ) (28297880251,28537305831), powerIntervalFromScaled (36811595751682923/500000000000000000:ℚ) (222482873306,223701927675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660)⟩,⟨powerIntervalFromScaled (9112932400621831/100000000000000000:ℚ) (303694632315,305222262631), powerIntervalFromScaled (75468308295982923/500000000000000000:ℚ) (634008223010,636524289370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19785332867010,19847359416563), powerIntervalFromScaled (1179165737/856582400:ℚ) (20072267496362,20136523491386)⟩,⟨powerIntervalFromScaled (96235155963167077/500000000000000000:ℚ) (903837260466,906962241252), powerIntervalFromScaled (25763639196638169/100000000000000000:ℚ) (1383015441020,1386949755623)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17337244562068,17381062223893), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141)⟩,⟨powerIntervalFromScaled (3027994630964469/1000000000000000000:ℚ) (2117003911,2142878822), powerIntervalFromScaled (6944171644176817/62500000000000000:ℚ) (405514774507,407385405228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660), powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003)⟩,⟨powerIntervalFromScaled (66745856244764469/1000000000000000000:ℚ) (192827692618,193924087098), powerIntervalFromScaled (11488459302564317/62500000000000000:ℚ) (845166391929,848170256988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20072267496362,20136523491386), powerIntervalFromScaled (527069327/377904000:ℚ) (20652852061594,20721676850271)⟩,⟨powerIntervalFromScaled (10149721695160683/62500000000000000:ℚ) (705427119873,708118069816), powerIntervalFromScaled (287727965882035531/1000000000000000000:ℚ) (1624832942522,1629078181853)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18202884870281,18252969412992)⟩,⟨powerIntervalFromScaled (9023369326160141/500000000000000000:ℚ) (28614201576,28855842919), powerIntervalFromScaled (3240180510733941/25000000000000000:ℚ) (507666340547,509843690603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768)⟩,⟨powerIntervalFromScaled (35972699487360141/500000000000000000:ℚ) (215125794107,216314981385), powerIntervalFromScaled (4821808835366441/25000000000000000:ℚ) (906592605110,909723136231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20652852061594,20721676850271), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21242407926504,21315949325645)⟩,⟨powerIntervalFromScaled (3973921747716059/25000000000000000:ℚ) (683744209105,686383215521), powerIntervalFromScaled (144125626306489859/500000000000000000:ℚ) (1629145332707,1633395622497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18202884870281,18252969412992), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608)⟩,⟨powerIntervalFromScaled (17621731158182871/500000000000000000:ℚ) (75962779147,76496950490), powerIntervalFromScaled (150284493869606819/1000000000000000000:ℚ) (630016417907,632522379271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389)⟩,⟨powerIntervalFromScaled (39502136669132871/500000000000000000:ℚ) (246595821129,247910364951), powerIntervalFromScaled (203793467096606819/1000000000000000000:ℚ) (982437780192,985716484659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21242407926504,21315949325645), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21840955965049,21919363315608)⟩,⟨powerIntervalFromScaled (153667811752693181/1000000000000000000:ℚ) (650812371509,653370582391), powerIntervalFromScaled (143464885591817129/500000000000000000:ℚ) (1618261971513,1622499483595)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608), powerIntervalFromScaled (23047498903/17131648000:ℚ) (19091399248481,19148114091952)⟩,⟨powerIntervalFromScaled (13659202360517689/250000000000000000:ℚ) (143995911389,144875388564), powerIntervalFromScaled (173155471855043459/1000000000000000000:ℚ) (774631291985,777481747220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468)⟩,⟨powerIntervalFromScaled (21984991222617689/250000000000000000:ℚ) (288315553377,289787447832), powerIntervalFromScaled (216594499592743459/1000000000000000000:ℚ) (1073738524209,1077184468078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21840955965049,21919363315608), powerIntervalFromScaled (18618970307/12848736000:ℚ) (22448516832742,22531940986714)⟩,⟨powerIntervalFromScaled (146512412088056541/1000000000000000000:ℚ) (607082906578,609530100556), powerIntervalFromScaled (70936470008532311/250000000000000000:ℚ) (1592134756643,1596341162950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (19091399248481,19148114091952), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19544262462075,19604430783936)⟩,⟨powerIntervalFromScaled (76244847228646203/1000000000000000000:ℚ) (234133210773,235398848205), powerIntervalFromScaled (19823654868607337/100000000000000000:ℚ) (943606540907,946810478851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466)⟩,⟨powerIntervalFromScaled (98769398175646203/1000000000000000000:ℚ) (341538782274,343198895316), powerIntervalFromScaled (23129076484977337/100000000000000000:ℚ) (1181647074682,1185276333671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18618970307/12848736000:ℚ) (22448516832742,22531940986714), powerIntervalFromScaled (1885184137/1284873600:ℚ) (23065110971665,23153704279248)⟩,⟨powerIntervalFromScaled (13747520974002663/100000000000000000:ℚ) (553241153977,555545388102), powerIntervalFromScaled (278682502302553797/1000000000000000000:ℚ) (1550860973042,1555016980743)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19544262462075,19604430783936), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (150476876896362769/500000000000000000:ℚ) (1734920078448,1739289212221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (161653613340762769/500000000000000000:ℚ) (1926053532206,1930614257619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (23065110971665,23153704279248), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (25565548583137231/500000000000000000:ℚ) (130719034935,131535690947), powerIntervalFromScaled (167871518261398209/500000000000000000:ℚ) (2035068531049,2039726134822)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T31Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T31Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T31Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T31Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T31Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T31Pack4Fast.wy smallRowParametersB8T31Pack4Fast.wz smallRowParametersB8T31Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T32Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9262878273129/8000000000000:ℚ),(5827318273129/8000000000000:ℚ),(-495879/1000000:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (85987307/1606092000:ℚ) (16435162560,16923390076)⟩,⟨powerIntervalFromScaled (821758127887231/500000000000000000:ℚ) (868172680,879909352), powerIntervalFromScaled (1062839709340202759/1000000000000000000:ℚ) (10928322746926,10929717873778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1062839709340202759/1000000000000000000:ℚ) (10928322746926,10929717873778)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (16435162560,16923390076), powerIntervalFromScaled (477677323/3212184000:ℚ) (153961424050,156923713656)⟩,⟨powerIntervalFromScaled (107892974145311771/125000000000000000:ℚ) (8067955549324,8070443036611), powerIntervalFromScaled (1075222377345685881/1000000000000000000:ℚ) (11114273431908,11115961990684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071)⟩,⟨powerIntervalFromScaled (94887039840124271/125000000000000000:ℚ) (6689400520752,6693263595414), powerIntervalFromScaled (1051407110211585881/1000000000000000000:ℚ) (10757515097677,10758644702197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (47683034,50427057), powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249)⟩,⟨powerIntervalFromScaled (104555697362899271/125000000000000000:ℚ) (7706526013686,7709409419020), powerIntervalFromScaled (1073525270034685881/1000000000000000000:ℚ) (11088729833370,11090377816929)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (153961424050,156923713656), powerIntervalFromScaled (1605006583/6424368000:ℚ) (479562961118,486260697895)⟩,⟨powerIntervalFromScaled (1024147923658031759/1000000000000000000:ℚ) (10353674566502,10354192045709), powerIntervalFromScaled (1100424624530374121/1000000000000000000:ℚ) (11495757825057,11498062315382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723)⟩,⟨powerIntervalFromScaled (871944429375231759/1000000000000000000:ℚ) (8188231171506,8190581703445), powerIntervalFromScaled (997241043886674121/1000000000000000000:ℚ) (9959780156330,9959837792485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (417803897592,423905856249), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243)⟩,⟨powerIntervalFromScaled (971350959723231759/1000000000000000000:ℚ) (9584852358524,9585435944362), powerIntervalFromScaled (1074040377176174121/1000000000000000000:ℚ) (11096480895889,11098141182824)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (479562961118,486260697895), powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636)⟩,⟨powerIntervalFromScaled (7918442603548263/7812500000000000:ℚ) (10198137381778,10198425107599), powerIntervalFromScaled (539866851944212769/500000000000000000:ℚ) (11182264070791,11184061042128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (464166932034362769/500000000000000000:ℚ) (8972006979330,8973404584979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1003639141810,1014230337243), powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616)⟩,⟨powerIntervalFromScaled (905056453961111/976562500000000:ℚ) (8950078223403,8951503867397), powerIntervalFromScaled (513663042909612769/500000000000000000:ℚ) (10400508631890,10401095954003)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB8T32Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1757582242293,1771591262864)⟩,⟨powerIntervalFromScaled (594081796071/625000000000:ℚ) (9286648171899,9287635101126), powerIntervalFromScaled (32464390503122573/31250000000000000:ℚ) (10571037463041,10571881648308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952)⟩,⟨powerIntervalFromScaled (217121337439/312500000000:ℚ) (5879058093460,5883544006447), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1873553144817,1887935602616), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3043541802027,3060118678687)⟩,⟨powerIntervalFromScaled (8216781321313/10000000000000:ℚ) (7508861289005,7511951006175), powerIntervalFromScaled (29764166137516323/31250000000000000:ℚ) (9314058745929,9315009166795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1757582242293,1771591262864), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2734717659256,2750956169421)⟩,⟨powerIntervalFromScaled (864463616122525879/1000000000000000000:ℚ) (8085957472023,8088424623621), powerIntervalFromScaled (1006847782323168241/1000000000000000000:ℚ) (10099901988075,10100046361366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952), powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725)⟩,⟨powerIntervalFromScaled (554160587292125879/1000000000000000000:ℚ) (4227049195284,4232278916731), powerIntervalFromScaled (751363687730368241/1000000000000000000:ℚ) (6590232765069,6594179990029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3043541802027,3060118678687), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949)⟩,⟨powerIntervalFromScaled (685258380669725879/1000000000000000000:ℚ) (5761800122784,5766363375832), powerIntervalFromScaled (878251826349768241/1000000000000000000:ℚ) (8274775993322,8277026408641)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2734717659256,2750956169421), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3949894298103,3966683495809)⟩,⟨powerIntervalFromScaled (785181612081014119/1000000000000000000:ℚ) (7027345021424,7030905670938), powerIntervalFromScaled (197426885368081793/200000000000000000:ℚ) (9812882956252,9813149114458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556)⟩,⟨powerIntervalFromScaled (418792203706314119/1000000000000000000:ℚ) (2809334452099,2814460797765), powerIntervalFromScaled (135328733440821793/200000000000000000:ℚ) (5656444336094,5661074160097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4526595976916,4543008523949), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6333735458711,6346957389750)⟩,⟨powerIntervalFromScaled (547154222686914119/1000000000000000000:ℚ) (4149317000872,4154561274251), powerIntervalFromScaled (161589319014881793/200000000000000000:ℚ) (7326518227525,7329791649876)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3949894298103,3966683495809), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5410857819672,5426053669701)⟩,⟨powerIntervalFromScaled (22396984921405721/31250000000000000:ℚ) (6151507033331,6155800399903), powerIntervalFromScaled (122694300707700729/125000000000000000:ℚ) (9732073387530,9732452914315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (4576124365098173/15625000000000000:ℚ) (1667379963507,1671674318996), powerIntervalFromScaled (76804004719825729/125000000000000000:ℚ) (4914094566929,4919110412987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6333735458711,6346957389750), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651)⟩,⟨powerIntervalFromScaled (12850331062186971/31250000000000000:ℚ) (2735454955530,2740551359664), powerIntervalFromScaled (92896286200100729/125000000000000000:ℚ) (6485665555331,6489699192680)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB8T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5410857819672,5426053669701), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6235671449785,6249133907935)⟩,⟨powerIntervalFromScaled (749911485674097241/1000000000000000000:ℚ) (6571660896740,6575623644084), powerIntervalFromScaled (908308497140304339/1000000000000000000:ℚ) (8691092568677,8692843473591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10779318347342,10783029654561)⟩,⟨powerIntervalFromScaled (296521911011497241/1000000000000000000:ℚ) (1697778408545,1702106897614), powerIntervalFromScaled (483108688158204339/1000000000000000000:ℚ) (3460280392202,3465557339471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8474575619446,8480982904651), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9672842375906,9674311650428)⟩,⟨powerIntervalFromScaled (407393711424797241/1000000000000000000:ℚ) (2698496179592,2703576534373), powerIntervalFromScaled (601936717162904339/1000000000000000000:ℚ) (4769000471673,4774073669518)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6235671449785,6249133907935), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7124431212986,7135469780602)⟩,⟨powerIntervalFromScaled (73400164468646689/100000000000000000:ℚ) (6369277450206,6373404422161), powerIntervalFromScaled (454446357745041463/500000000000000000:ℚ) (8699248073976,8700988903438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10779318347342,10783029654561), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339)⟩,⟨powerIntervalFromScaled (25052235351276689/100000000000000000:ℚ) (1327663417819,1331518362938), powerIntervalFromScaled (227264012867191463/500000000000000000:ℚ) (3165763033024,3170995853213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9672842375906,9674311650428), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10953099720855,10957674720785)⟩,⟨powerIntervalFromScaled (35178115066816689/100000000000000000:ℚ) (2178415479040,2183187761144), powerIntervalFromScaled (282587811438991463/500000000000000000:ℚ) (4350168628033,4355371116092)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7124431212986,7135469780602), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8077880987042,8085758196075)⟩,⟨powerIntervalFromScaled (721986071582502667/1000000000000000000:ℚ) (6217757532715,6222001431440), powerIntervalFromScaled (913493337510425999/1000000000000000000:ℚ) (8763555291747,8765216291672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13208295543947,13225165666979)⟩,⟨powerIntervalFromScaled (208045324492102667/1000000000000000000:ℚ) (1012479834582,1015814862883), powerIntervalFromScaled (429892770780225999/1000000000000000000:ℚ) (2918614399503,2923779936951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10953099720855,10957674720785), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12318228039585,12330014818633)⟩,⟨powerIntervalFromScaled (297560409326702667/1000000000000000000:ℚ) (1706458996361,1710797088393), powerIntervalFromScaled (530626486723525999/1000000000000000000:ℚ) (3967759240554,3973029288413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8077880987042,8085758196075), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9096729856259,9100663073136)⟩,⟨powerIntervalFromScaled (178501686964419749/250000000000000000:ℚ) (6117771992160,6122090155279), powerIntervalFromScaled (461108176406639943/500000000000000000:ℚ) (8885893104149,8887400372411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13208295543947,13225165666979), powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709)⟩,⟨powerIntervalFromScaled (42310099075094749/250000000000000000:ℚ) (749215582332,752008536293), powerIntervalFromScaled (204587448561389943/500000000000000000:ℚ) (2715723679491,2720811605193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12318228039585,12330014818633), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266)⟩,⟨powerIntervalFromScaled (61249177436169749/250000000000000000:ℚ) (1285163943825,1288955703378), powerIntervalFromScaled (249090823779489943/500000000000000000:ℚ) (3618884764857,3624170353236)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9096729856259,9100663073136), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10180818620458,10181655552218)⟩,⟨powerIntervalFromScaled (710108635616698609/1000000000000000000:ℚ) (6069112088424,6073465547875), powerIntervalFromScaled (58447388555483067/62500000000000000:ℚ) (9068378379121,9069651854625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386)⟩,⟨powerIntervalFromScaled (134242928099898609/1000000000000000000:ℚ) (534369432678,536621808854), powerIntervalFromScaled (24530427512814317/62500000000000000:ℚ) (2555679198815,2560690609053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13770538373035,13790763454266), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15310836997491,15340783887675)⟩,⟨powerIntervalFromScaled (194195802070998609/1000000000000000000:ℚ) (915681310598,918830064685), powerIntervalFromScaled (29236085325633067/62500000000000000:ℚ) (3301269957927,3306527758098)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10180818620458,10181655552218), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11326832136779,11333307393268)⟩,⟨powerIntervalFromScaled (355006470312360141/500000000000000000:ℚ) (6067919071026,6072273388841), powerIntervalFromScaled (952491118851906819/1000000000000000000:ℚ) (9314597995511,9315547696985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561)⟩,⟨powerIntervalFromScaled (51588255247710141/500000000000000000:ℚ) (363994633225,365730454652), powerIntervalFromScaled (379931911043806819/1000000000000000000:ℚ) (2437307106370,2442252706597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15310836997491,15340783887675), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381)⟩,⟨powerIntervalFromScaled (72626581056710141/500000000000000000:ℚ) (599486680834,601914136691), powerIntervalFromScaled (439489281148606819/1000000000000000000:ℚ) (3014137762906,3019332735869)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11326832136779,11333307393268), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11924718656145,11934351391290)⟩,⟨powerIntervalFromScaled (194003269877067689/250000000000000000:ℚ) (6907966977589,6911637180694), powerIntervalFromScaled (904899970738943459/1000000000000000000:ℚ) (8643558599560,8645368010027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761)⟩,⟨powerIntervalFromScaled (38398744190292689/250000000000000000:ℚ) (650362450394,652919541093), powerIntervalFromScaled (301812369321643459/1000000000000000000:ℚ) (1742144998022,1746521904569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16939897859794,16980905178381), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17787947831227,17835004093099)⟩,⟨powerIntervalFromScaled (46486952331842689/250000000000000000:ℚ) (859506872353,862540866936), powerIntervalFromScaled (343593398437443459/1000000000000000000:ℚ) (2104850863192,2109566044921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11924718656145,11934351391290), powerIntervalFromScaled (950273073/856582400:ℚ) (12539286422005,12552308816992)⟩,⟨powerIntervalFromScaled (781457043923046203/1000000000000000000:ℚ) (6978772064334,6982377643269), powerIntervalFromScaled (91490460791967337/100000000000000000:ℚ) (8783311774333,8784948112879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516)⟩,⟨powerIntervalFromScaled (143394540970646203/1000000000000000000:ℚ) (588329973664,590728188071), powerIntervalFromScaled (29646288058617337/100000000000000000:ℚ) (1697285403999,1701613345767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17787947831227,17835004093099), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18658465321990,18711925073642)⟩,⟨powerIntervalFromScaled (165495418258046203/1000000000000000000:ℚ) (725155119557,727892495516), powerIntervalFromScaled (32858169041147337/100000000000000000:ℚ) (1972060026064,1976662689467)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12539286422005,12552308816992), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13170604799467,13187253916703)⟩,⟨powerIntervalFromScaled (394009505344151791/500000000000000000:ℚ) (7064419214334,7067945246363), powerIntervalFromScaled (231510310956095121/250000000000000000:ℚ) (8939704044228,8941142925923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064)⟩,⟨powerIntervalFromScaled (67125218676101791/500000000000000000:ℚ) (534413036352,536665533441), powerIntervalFromScaled (73046709161545121/250000000000000000:ℚ) (1661693233578,1665981115567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18658465321990,18711925073642), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19551539148237,19611763360179)⟩,⟨powerIntervalFromScaled (72784033170351791/500000000000000000:ℚ) (601383469172,603815866578), powerIntervalFromScaled (78530838456470121/250000000000000000:ℚ) (1846767639058,1851252361484)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13170604799467,13187253916703), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (795709896038728609/1000000000000000000:ℚ) (7165218186373,7168648691975), powerIntervalFromScaled (469159760026762769/500000000000000000:ℚ) (9113130920576,9114346252723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (126174600417228609/1000000000000000000:ℚ) (488172987417,490294296550), powerIntervalFromScaled (144497439133562769/500000000000000000:ℚ) (1635279708669,1639537154474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19551539148237,19611763360179), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (126174600417228609/1000000000000000000:ℚ) (488172987417,490294296550), powerIntervalFromScaled (150113042588262769/500000000000000000:ℚ) (1728804423617,1733166944202)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T32Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T32Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (699688308701302759/1000000000000000000:ℚ) (5939637578038,5944082215441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (840917902363202759/1000000000000000000:ℚ) (7766706617848,7769525757079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (699688308701302759/1000000000000000000:ℚ) (5939637578038,5944082215441)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538)⟩,⟨powerIntervalFromScaled (56383279821786771/125000000000000000:ℚ) (3130653231679,3135878234795), powerIntervalFromScaled (9813760078026827/15625000000000000:ℚ) (5074133962213,5079079423431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (70065316823661771/125000000000000000:ℚ) (4298023647315,4303238288587), powerIntervalFromScaled (23695892564425529/31250000000000000:ℚ) (6678762643600,6682634846742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890)⟩,⟨powerIntervalFromScaled (43295055129886771/125000000000000000:ℚ) (2129622988350,2134357804337), powerIntervalFromScaled (17228382014800529/31250000000000000:ℚ) (4195348880442,4200584786339)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4569080694263,4585451678343)⟩,⟨powerIntervalFromScaled (107245727879938207/200000000000000000:ℚ) (4029012658141,4034275316973), powerIntervalFromScaled (613293162924516351/1000000000000000000:ℚ) (4900813543286,4905834897428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978)⟩,⟨powerIntervalFromScaled (126478396727238207/200000000000000000:ℚ) (5125021524415,5129943076309), powerIntervalFromScaled (722753503159916351/1000000000000000000:ℚ) (6227400731069,6231637344721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5309386079915,5324757234890), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227)⟩,⟨powerIntervalFromScaled (83234667582258207/200000000000000000:ℚ) (2783744782266,2788861076785), powerIntervalFromScaled (508461440815016351/1000000000000000000:ℚ) (3728327017252,3733612720315)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4569080694263,4585451678343), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4727475300989,4743675576238)⟩,⟨powerIntervalFromScaled (281999775107570491/500000000000000000:ℚ) (4336970265640,4342175915030), powerIntervalFromScaled (600684455895827123/1000000000000000000:ℚ) (4754534928292,4759613499755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978), powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995)⟩,⟨powerIntervalFromScaled (326393833119720491/500000000000000000:ℚ) (5367906473474,5372704037744), powerIntervalFromScaled (696894110512527123/1000000000000000000:ℚ) (5905068730140,5909537030081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5771501009981,5786004693227), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586)⟩,⟨powerIntervalFromScaled (217962411040170491/500000000000000000:ℚ) (2978544380919,2983728901541), powerIntervalFromScaled (480442424324027123/1000000000000000000:ℚ) (3432458314687,3437732683142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4727475300989,4743675576238), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (600782508239185881/1000000000000000000:ℚ) (4755667084914,4760745238083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (40446223294426627/62500000000000000:ℚ) (5300291722149,5305125417853), powerIntervalFromScaled (689632515455685881/1000000000000000000:ℚ) (5815528193783,5820056430193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6010434732082,6024422857586), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325)⟩,⟨powerIntervalFromScaled (26868225655964127/62500000000000000:ℚ) (2918602908669,2923768442310), powerIntervalFromScaled (472486565129885881/1000000000000000000:ℚ) (3349861357116,3355126151539)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5053085257013,5068859442188)⟩,⟨powerIntervalFromScaled (565888049228731759/1000000000000000000:ℚ) (4358169895450,4363370439010), powerIntervalFromScaled (119676370773955327/200000000000000000:ℚ) (4727972431531,4733060705707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935)⟩,⟨powerIntervalFromScaled (638452310254031759/1000000000000000000:ℚ) (5196822091753,5201708676613), powerIntervalFromScaled (135875627576795327/200000000000000000:ℚ) (5689819964864,5694429002143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217)⟩,⟨powerIntervalFromScaled (421080499725831759/1000000000000000000:ℚ) (2831754218294,2836889094739), powerIntervalFromScaled (92359634786235327/200000000000000000:ℚ) (3239897026534,3245144522750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5053085257013,5068859442188), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5220317630443,5235835381942)⟩,⟨powerIntervalFromScaled (140764981646493289/250000000000000000:ℚ) (4326434497295,4331642628882), powerIntervalFromScaled (593537007512229659/1000000000000000000:ℚ) (4672236055006,4677343990739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969)⟩,⟨powerIntervalFromScaled (156692360670818289/250000000000000000:ℚ) (5058689287149,5063641860434), powerIntervalFromScaled (666182195100829659/1000000000000000000:ℚ) (5529328454284,5534034845175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6504147374527,6516934937217), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932)⟩,⟨powerIntervalFromScaled (102384295421743289/250000000000000000:ℚ) (2719231886606,2724321334777), powerIntervalFromScaled (448430795760829659/1000000000000000000:ℚ) (3104006995289,3109225688581)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5220317630443,5235835381942), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5390512778311,5405744477405)⟩,⟨powerIntervalFromScaled (55778417185685459/100000000000000000:ℚ) (4267428679831,4272650029680), powerIntervalFromScaled (586309367868075853/1000000000000000000:ℚ) (4589474860695,4594610227051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4846131945814,4862188434551)⟩,⟨powerIntervalFromScaled (61213977614225459/100000000000000000:ℚ) (4887374813547,4892401688596), powerIntervalFromScaled (650102868768375853/1000000000000000000:ℚ) (5335732478815,5340547389350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6758962553020,6771062830932), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7019107375751,7030460869076)⟩,⟨powerIntervalFromScaled (39531253268975459/100000000000000000:ℚ) (2582563105052,2587588350582), powerIntervalFromScaled (432444875610375853/1000000000000000000:ℚ) (2943923459769,2949097227549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5390512778311,5405744477405), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5563678958908,5578594473444)⟩,⟨powerIntervalFromScaled (550119156518492109/1000000000000000000:ℚ) (4182156112056,4187394490557), powerIntervalFromScaled (576769489104274121/1000000000000000000:ℚ) (4480952042263,4486120125059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4846131945814,4862188434551), powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910)⟩,⟨powerIntervalFromScaled (594618802771892109/1000000000000000000:ℚ) (4684663278994,4689766913177), powerIntervalFromScaled (631207572353974121/1000000000000000000:ℚ) (5111025785302,5115953985645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7019107375751,7030460869076), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829)⟩,⟨powerIntervalFromScaled (378464060179992109/1000000000000000000:ℚ) (2423583388928,2428520832483), powerIntervalFromScaled (413910029360274121/1000000000000000000:ℚ) (2761688771208,2766796131508)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5563678958908,5578594473444), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5918956970361,5933147690007)⟩,⟨powerIntervalFromScaled (16320518753658677/31250000000000000:ℚ) (3876795557875,3882074067119), powerIntervalFromScaled (568720944706312827/1000000000000000000:ℚ) (4390031873113,4395224464646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5685765911658,5700443696059)⟩,⟨powerIntervalFromScaled (17047718734746177/31250000000000000:ℚ) (4131328784082,4136576128501), powerIntervalFromScaled (613296811238512827/1000000000000000000:ℚ) (4900856070162,4905877406749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7284599334954,7295145436829), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7831693435916,7840438568076)⟩,⟨powerIntervalFromScaled (2590058689923263/7812500000000000:ℚ) (1997903122556,2002528664704), powerIntervalFromScaled (396628907101712827/1000000000000000000:ℚ) (2595117384318,2600148952699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5918956970361,5933147690007), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (495060192411245347/1000000000000000000:ℚ) (3585856217056,3591140843720), powerIntervalFromScaled (267897151482062769/500000000000000000:ℚ) (4024253119963,4029516401112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5685765911658,5700443696059), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (495060192411245347/1000000000000000000:ℚ) (3585856217056,3591140843720), powerIntervalFromScaled (279556704417212769/500000000000000000:ℚ) (4282271291798,4287489426287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7831693435916,7840438568076), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (284308825479445347/1000000000000000000:ℚ) (1596744584425,1600956523463), powerIntervalFromScaled (172260328204312769/500000000000000000:ℚ) (2113142042774,2117863842453)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7056925768686,7068167004680)⟩,⟨powerIntervalFromScaled (105218324883/250000000000:ℚ) (2829721851041,2834855964704), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408)⟩,⟨powerIntervalFromScaled (230079020787/625000000000:ℚ) (2327625248284,2332502503449), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9603054798859,9604831038755)⟩,⟨powerIntervalFromScaled (334413792249/2000000000000:ℚ) (736120250826,738883095723), powerIntervalFromScaled (9367831871003823/31250000000000000:ℚ) (1724979945448,1729338314621)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7056925768686,7068167004680), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758)⟩,⟨powerIntervalFromScaled (351070715088825879/1000000000000000000:ℚ) (2172000988117,2176768435174), powerIntervalFromScaled (476913429683868241/1000000000000000000:ℚ) (3395742573562,3401013042734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408), powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983)⟩,⟨powerIntervalFromScaled (237172506566325879/1000000000000000000:ℚ) (1225735067353,1229435066750), powerIntervalFromScaled (424000039968768241/1000000000000000000:ℚ) (2860439871429,2865585291284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9603054798859,9604831038755), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286)⟩,⟨powerIntervalFromScaled (50195382036025879/1000000000000000000:ℚ) (127244191809,128044092551), powerIntervalFromScaled (222300526666568241/1000000000000000000:ℚ) (1115249172793,1118767399925)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8304372690755,8311421234801)⟩,⟨powerIntervalFromScaled (350707838181814119/1000000000000000000:ℚ) (2168726884782,2173491853431), powerIntervalFromScaled (214691710714629509/500000000000000000:ℚ) (2913571446722,2918735306660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9787175196991,9788136631628)⟩,⟨powerIntervalFromScaled (203036298499114119/1000000000000000000:ℚ) (977117830478,980386424327), powerIntervalFromScaled (157525615425629509/500000000000000000:ℚ) (1854730461882,1859223035022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11564486984799,11572200301943)⟩,⟨powerIntervalFromScaled (24629931467614119/1000000000000000000:ℚ) (45040405056,45391184451), powerIntervalFromScaled (64037362312029509/500000000000000000:ℚ) (498933869136,501086250244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8304372690755,8311421234801), powerIntervalFromScaled (355453673/377904000:ℚ) (8744788762879,8750146172731)⟩,⟨powerIntervalFromScaled (340965333920383649/1000000000000000000:ℚ) (2081407519314,2086103734182), powerIntervalFromScaled (86033784738101793/200000000000000000:ℚ) (2921349673292,2926516115379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9787175196991,9788136631628), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086)⟩,⟨powerIntervalFromScaled (157088799484883649/1000000000000000000:ℚ) (672054504406,674665098319), powerIntervalFromScaled (56377734613381793/200000000000000000:ℚ) (1576956288092,1581144341243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11564486984799,11572200301943), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20831498857221793/200000000000000000:ℚ) (369053940060,370806538560)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8744788762879,8750146172731), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9197598367205,9201111877710)⟩,⟨powerIntervalFromScaled (2649982005344399/7812500000000000:ℚ) (2065686037576,2070369320660), powerIntervalFromScaled (87842991380492551/200000000000000000:ℚ) (3011393741814,3016587930537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494)⟩,⟨powerIntervalFromScaled (912522631294399/7812500000000000:ℚ) (436194356231,438160623657), powerIntervalFromScaled (51015864376572551/200000000000000000:ℚ) (1363037922543,1366943965512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12261625358417,12273098683807), powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17506259469732551/200000000000000000:ℚ) (286363197316,287827932879)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9197598367205,9201111877710), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9428667785102,9431200961728)⟩,⟨powerIntervalFromScaled (184521210716334299/500000000000000000:ℚ) (2336078508119,2340961290434), powerIntervalFromScaled (212061604841550539/500000000000000000:ℚ) (2861652060654,2866797916920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11846896199500,11856109971589)⟩,⟨powerIntervalFromScaled (63275760223284299/500000000000000000:ℚ) (490301709411,492429192082), powerIntervalFromScaled (101035933548650539/500000000000000000:ℚ) (970354798997,973610479448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12980903554989,12996447913310), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22896345452350539/500000000000000000:ℚ) (111296748991,112017935415)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9428667785102,9431200961728), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (93953561889460743/250000000000000000:ℚ) (2398870685449,2403793159058), powerIntervalFromScaled (54209632120213229/125000000000000000:ℚ) (2956167495774,2961345132891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11846896199500,11856109971589), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (28166593987310743/250000000000000000:ℚ) (413844886364,415741804789), powerIntervalFromScaled (23981776940238229/125000000000000000:ℚ) (899620036726,902736498966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13348877818437,13366576634683), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5207006703525729/125000000000000000:ℚ) (96939985672,97587493185)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900169385909,9900622960868)⟩,⟨powerIntervalFromScaled (384762580380797241/1000000000000000000:ℚ) (2482643208375,2487614968244), powerIntervalFromScaled (445419505577295679/1000000000000000000:ℚ) (3073648497605,3078859601466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191)⟩,⟨powerIntervalFromScaled (100394740748497241/1000000000000000000:ℚ) (349768110947,351456208413), powerIntervalFromScaled (183280146709495679/1000000000000000000:ℚ) (841579166798,844575440536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39462492716395679/1000000000000000000:ℚ) (89584414021,90193009340)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900169385909,9900622960868), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139968250816,10140614800182)⟩,⟨powerIntervalFromScaled (395852826498166031/1000000000000000000:ℚ) (2587713577424,2592741427526), powerIntervalFromScaled (459377340516604339/1000000000000000000:ℚ) (3215151793408,3220394664572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12730197377609,12744301357191), powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885)⟩,⟨powerIntervalFromScaled (89764579327866031/1000000000000000000:ℚ) (297083092248,298586902401), powerIntervalFromScaled (176374541346604339/1000000000000000000:ℚ) (795727359568,798624629884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14101560930819,14123811090724), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41180085828933969/1000000000000000000:ℚ) (95328483018,95967536546)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139968250816,10140614800182), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10382411224491,10384198679620)⟩,⟨powerIntervalFromScaled (40912875478466689/100000000000000000:ℚ) (2715276959295,2720364690665), powerIntervalFromScaled (475640712701443701/1000000000000000000:ℚ) (3382531696783,3387800623785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459)⟩,⟨powerIntervalFromScaled (8080237410076689/100000000000000000:ℚ) (254825289012,256171626589), powerIntervalFromScaled (171161019658843701/1000000000000000000:ℚ) (761650480793,764471720317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14486295082903,14510943923453), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4282854368603311/100000000000000000:ℚ) (100945749108,101614104784)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10382411224491,10384198679620), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10627957931340,10630927494172)⟩,⟨powerIntervalFromScaled (42466287642214789/100000000000000000:ℚ) (2866965157901,2872112918284), powerIntervalFromScaled (247109369009741463/500000000000000000:ℚ) (3576968981672,3582253275139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13647977917513,13667462486459), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239)⟩,⟨powerIntervalFromScaled (7353328261544789/100000000000000000:ℚ) (222086655936,223304110847), powerIntervalFromScaled (83831034358641463/500000000000000000:ℚ) (739045159090,741814757869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14876640953084,14903771664327), powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22397882580091463/500000000000000000:ℚ) (107780034094,108483434112)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10627957931340,10630927494172), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10876614367569,10880807657530)⟩,⟨powerIntervalFromScaled (442481125437002667/1000000000000000000:ℚ) (3044115659519,3049318967126), powerIntervalFromScaled (515089384913840119/1000000000000000000:ℚ) (3799431814281,3804715110995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207)⟩,⟨powerIntervalFromScaled (67981270569302667/1000000000000000000:ℚ) (198056011250,199174481900), powerIntervalFromScaled (165899151091740119/1000000000000000000:ℚ) (727737097120,730480491639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15272610875339,15302307526349), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15674217061638,15706564593402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50624090513940119/1000000000000000000:ℚ) (128832575811,129640152314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10876614367569,10880807657530), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11128386477173,11133845528219)⟩,⟨powerIntervalFromScaled (462608330614139131/1000000000000000000:ℚ) (3248191585517,3253440571199), powerIntervalFromScaled (538275022052125999/1000000000000000000:ℚ) (4051461079376,4056720694375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302)⟩,⟨powerIntervalFromScaled (64169225405839131/1000000000000000000:ℚ) (182066061405,183116365892), powerIntervalFromScaled (165892798363225999/1000000000000000000:ℚ) (727696447409,730439747277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15674217061638,15706564593402), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58514752645225999/1000000000000000000:ℚ) (159144184899,160093186901)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11128386477173,11133845528219), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11383280152926,11390047410637)⟩,⟨powerIntervalFromScaled (121267078526894749/250000000000000000:ℚ) (3480773782484,3486052423670), powerIntervalFromScaled (140949285673620233/250000000000000000:ℚ) (4334700039043,4339906226401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335)⟩,⟨powerIntervalFromScaled (15529763534444749/250000000000000000:ℚ) (173643385446,174656979733), powerIntervalFromScaled (41915673051445233/250000000000000000:ℚ) (739049168086,741818776111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16081471604585,16116555823039), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16494386479981,16532294049168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17122157488320233/250000000000000000:ℚ) (200215877438,201343409560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11383280152926,11390047410637), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11641301237362,11649419556083)⟩,⟨powerIntervalFromScaled (509883977062057893/1000000000000000000:ℚ) (3743552406004,3748837756382), powerIntervalFromScaled (295838218112439943/500000000000000000:ℚ) (4650886866111,4656002080796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519)⟩,⟨powerIntervalFromScaled (61851768218457893/1000000000000000000:ℚ) (172554578269,173563384578), powerIntervalFromScaled (85613867585089943/500000000000000000:ℚ) (762083579735,764905799131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16494386479981,16532294049168), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40282901759689943/500000000000000000:ℚ) (253737717347,255079875437)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11641301237362,11649419556083), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11902455523706,11911968163741)⟩,⟨powerIntervalFromScaled (537077374464398609/1000000000000000000:ℚ) (4038318356772,4043579775557), powerIntervalFromScaled (310966425519232923/500000000000000000:ℚ) (5001847224329,5006825388127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660)⟩,⟨powerIntervalFromScaled (63387557672498609/1000000000000000000:ℚ) (178839965627,179876277039), powerIntervalFromScaled (88303056429282923/500000000000000000:ℚ) (797251815526,800152437378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16912973549297,16953791984665), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17337244562068,17381062223893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47382809922482923/500000000000000000:ℚ) (321532274384,323123148058)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11902455523706,11911968163741), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12166748756793,12177699381640)⟩,⟨powerIntervalFromScaled (566669780981064469/1000000000000000000:ℚ) (4366954850809,4372153235129), powerIntervalFromScaled (40911603133939317/62500000000000000:ℚ) (5389487075577,5394272849720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660), powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003)⟩,⟨powerIntervalFromScaled (66745856244764469/1000000000000000000:ℚ) (192827692618,193924087098), powerIntervalFromScaled (11488459302564317/62500000000000000:ℚ) (845166391929,848170256988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17337244562068,17381062223893), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141)⟩,⟨powerIntervalFromScaled (3027994630964469/1000000000000000000:ℚ) (2117003911,2142878822), powerIntervalFromScaled (6944171644176817/62500000000000000:ℚ) (405514774507,407385405228)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12166748756793,12177699381640), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12434186633956,12446619307592)⟩,⟨powerIntervalFromScaled (299340874596160141/500000000000000000:ℚ) (4731429331028,4736516354571), powerIntervalFromScaled (17241336514286441/25000000000000000:ℚ) (5815785842422,5820313909191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768)⟩,⟨powerIntervalFromScaled (35972699487360141/500000000000000000:ℚ) (215125794107,216314981385), powerIntervalFromScaled (4821808835366441/25000000000000000:ℚ) (906592605110,909723136231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17767211158214,17814117245141), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18202884870281,18252969412992)⟩,⟨powerIntervalFromScaled (9023369326160141/500000000000000000:ℚ) (28614201576,28855842919), powerIntervalFromScaled (3240180510733941/25000000000000000:ℚ) (507666340547,509843690603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12434186633956,12446619307592), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12704774805889,12718733990098)⟩,⟨powerIntervalFromScaled (316566580683682871/500000000000000000:ℚ) (5133785860637,5138703221235), powerIntervalFromScaled (727154317502106819/1000000000000000000:ℚ) (6282790009618,6286984364795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389)⟩,⟨powerIntervalFromScaled (39502136669132871/500000000000000000:ℚ) (246595821129,247910364951), powerIntervalFromScaled (203793467096606819/1000000000000000000:ℚ) (982437780192,985716484659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18202884870281,18252969412992), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608)⟩,⟨powerIntervalFromScaled (17621731158182871/500000000000000000:ℚ) (75962779147,76496950490), powerIntervalFromScaled (150284493869606819/1000000000000000000:ℚ) (630016417907,632522379271)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12704774805889,12718733990098), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12978518877483,12994049429227)⟩,⟨powerIntervalFromScaled (167510818928642689/250000000000000000:ℚ) (5576138082764,5580816761135), powerIntervalFromScaled (767105703827943459/1000000000000000000:ℚ) (6792607211462,6796380469131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468)⟩,⟨powerIntervalFromScaled (21984991222617689/250000000000000000:ℚ) (288315553377,289787447832), powerIntervalFromScaled (216594499592743459/1000000000000000000:ℚ) (1073738524209,1077184468078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18644277125618,18697630980608), powerIntervalFromScaled (23047498903/17131648000:ℚ) (19091399248481,19148114091952)⟩,⟨powerIntervalFromScaled (13659202360517689/250000000000000000:ℚ) (143995911389,144875388564), powerIntervalFromScaled (173155471855043459/1000000000000000000:ℚ) (774631291985,777481747220)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12978518877483,12994049429227), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13255424408647,13272571577479)⟩,⟨powerIntervalFromScaled (709430767874346203/1000000000000000000:ℚ) (6060662786190,6065022317579), powerIntervalFromScaled (80952458578587337/100000000000000000:ℚ) (7347400823257,7350653534081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466)⟩,⟨powerIntervalFromScaled (98769398175646203/1000000000000000000:ℚ) (341538782274,343198895316), powerIntervalFromScaled (23129076484977337/100000000000000000:ℚ) (1181647074682,1185276333671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (19091399248481,19148114091952), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19544262462075,19604430783936)⟩,⟨powerIntervalFromScaled (76244847228646203/1000000000000000000:ℚ) (234133210773,235398848205), powerIntervalFromScaled (19823654868607337/100000000000000000:ℚ) (943606540907,946810478851)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13255424408647,13272571577479), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13535496915098,13554306340616)⟩,⟨powerIntervalFromScaled (375656884148501791/500000000000000000:ℚ) (6589594083760,6593541843778), powerIntervalFromScaled (213606861290045121/250000000000000000:ℚ) (7949385053885,7952005037686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129)⟩,⟨powerIntervalFromScaled (55754486772851791/500000000000000000:ℚ) (407658003493,409535421047), powerIntervalFromScaled (61974278176545121/250000000000000000:ℚ) (1307417651108,1311242744002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19544262462075,19604430783936), powerIntervalFromScaled (4155155623/3023232000:ℚ) (20002877890537,20066592988512)⟩,⟨powerIntervalFromScaled (50042551753701791/500000000000000000:ℚ) (348195629351,349878401244), powerIntervalFromScaled (56385909954345121/250000000000000000:ℚ) (1139062008135,1142620692391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13535496915098,13554306340616), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (795709896038728609/1000000000000000000:ℚ) (7165218186373,7168648691975), powerIntervalFromScaled (450915154245212769/500000000000000000:ℚ) (8600820521539,8602682214692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (126174600417228609/1000000000000000000:ℚ) (488172987417,490294296550), powerIntervalFromScaled (133213978784112769/500000000000000000:ℚ) (1452393474023,1456422785153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (20002877890537,20066592988512), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (126174600417228609/1000000000000000000:ℚ) (488172987417,490294296550), powerIntervalFromScaled (127546105473262769/500000000000000000:ℚ) (1363138390996,1367044577193)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T32Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T32Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T32Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T32Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T32Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T32Pack4Fast.wy smallRowParametersB8T32Pack4Fast.wz smallRowParametersB8T32Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8086574273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3787614273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-1559/20000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8536913273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3209313273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-57229/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8654877273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5323837273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-68819/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9262878273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5827318273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-495879/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T29Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T30Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB8T31Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB8T32Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
