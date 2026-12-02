-- Prove2me | solution 1 for Hlawka310.small_row_band_5_packet_9_10_11_12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:57:38.57352+00:00
-- url     : https://prove2.me/submissions/22d605c3-e1e5-426b-8916-d1c236a08a2b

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

def smallRowParametersB5T9Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(6516459273129/8000000000000:ℚ),(3864691273129/8000000000000:ℚ),(54511/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (2444473/151161600:ℚ) (1351719350,1408637009)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (140986125754924853/250000000000000000:ℚ) (4320483518888,4325815769846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (747574441/6424368000:ℚ) (95979816361,98066725524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (12240313/401523000:ℚ) (5316396053,5505243163)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (140986125754924853/250000000000000000:ℚ) (4320483518888,4325815769846)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2444473/151161600:ℚ) (1351719350,1408637009), powerIntervalFromScaled (559686231/2141456000:ℚ) (551097713946,558542538916)⟩,⟨powerIntervalFromScaled (464300546170194543/1000000000000000000:ℚ) (3249541410161,3254914330343), powerIntervalFromScaled (437613561253263229/500000000000000000:ℚ) (8226217620778,8228578690180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (95979816361,98066725524), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (417270284966694543/1000000000000000000:ℚ) (2778864937735,2784099807614), powerIntervalFromScaled (432882156402713229/500000000000000000:ℚ) (8096237734828,8098751071593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5316396053,5505243163), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (450314439917594543/1000000000000000000:ℚ) (3107137451286,3112479900287), powerIntervalFromScaled (437415327418113229/500000000000000000:ℚ) (8220758615149,8223126140593)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (551097713946,558542538916), powerIntervalFromScaled (663312269/2055797760:ℚ) (868706970528,878589340550)⟩,⟨powerIntervalFromScaled (785748282399381199/1000000000000000000:ℚ) (7023895858376,7027543646928), powerIntervalFromScaled (220868881036436877/250000000000000000:ℚ) (8340051236563,8342276475343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502)⟩,⟨powerIntervalFromScaled (730411933904181199/1000000000000000000:ℚ) (6311187039604,6315457730295), powerIntervalFromScaled (209195824825086877/250000000000000000:ℚ) (7702275561828,7705231489761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1066896923244,1078007781410)⟩,⟨powerIntervalFromScaled (765806438313381199/1000000000000000000:ℚ) (6764269150569,6768156748234), powerIntervalFromScaled (217401044686936877/250000000000000000:ℚ) (8148902372078,8151354380266)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (868706970528,878589340550), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1056811601470,1067864384165)⟩,⟨powerIntervalFromScaled (207557272381099551/250000000000000000:ℚ) (7614047738869,7617098782884), powerIntervalFromScaled (175937340422947413/200000000000000000:ℚ) (8287701221514,8289989211496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502), powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259)⟩,⟨powerIntervalFromScaled (192744444253749551/250000000000000000:ℚ) (6831297359585,6835124424457), powerIntervalFromScaled (164930146565367413/200000000000000000:ℚ) (7539210792049,7542341339937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1066896923244,1078007781410), powerIntervalFromScaled (497627963/1284873600:ℚ) (1288771253940,1301054223557)⟩,⟨powerIntervalFromScaled (201727526396299551/250000000000000000:ℚ) (7302776630112,7306151138388), powerIntervalFromScaled (171973541368627413/200000000000000000:ℚ) (8015575825078,8018182117432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1056811601470,1067864384165), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1264840937558,1277006637410)⟩,⟨powerIntervalFromScaled (418699358841387971/500000000000000000:ℚ) (7710576417652,7713523320021), powerIntervalFromScaled (44322977173606061/50000000000000000:ℚ) (8381354913518,8383530301599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160)⟩,⟨powerIntervalFromScaled (387201241253887971/500000000000000000:ℚ) (6875801939672,6879588278640), powerIntervalFromScaled (41374190894016061/50000000000000000:ℚ) (7577188974257,7580279311219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1288771253940,1301054223557), powerIntervalFromScaled (674132563/1606092000:ℚ) (1533295126766,1546664104888)⟩,⟨powerIntervalFromScaled (405216485467487971/500000000000000000:ℚ) (7349536294109,7352863434483), powerIntervalFromScaled (43163178911256061/50000000000000000:ℚ) (8061997929624,8064550869472)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1264840937558,1277006637410), powerIntervalFromScaled (5472194187/13705318400:ℚ) (1376411591101,1389106672908)⟩,⟨powerIntervalFromScaled (851893987709906601/1000000000000000000:ℚ) (7906909003019,7909638637832), powerIntervalFromScaled (877561887795162821/1000000000000000000:ℚ) (8258388576460,8260711491281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2022113253804,2037132789929)⟩,⟨powerIntervalFromScaled (787091376007806601/1000000000000000000:ℚ) (7041493138673,7045124157281), powerIntervalFromScaled (814813191898562821/1000000000000000000:ℚ) (7407807762343,7411075262251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1533295126766,1546664104888), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1664143153238,1678016709683)⟩,⟨powerIntervalFromScaled (823002984032406601/1000000000000000000:ℚ) (7517150207948,7520303984491), powerIntervalFromScaled (850716468874362821/1000000000000000000:ℚ) (7890901577741,7893649197256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (5472194187/13705318400:ℚ) (1376411591101,1389106672908), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1493062218225,1506265812994)⟩,⟨powerIntervalFromScaled (852147544215066599/1000000000000000000:ℚ) (7910357247875,7913083002276), powerIntervalFromScaled (877724474869319341/1000000000000000000:ℚ) (8260630363637,8262950612845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2022113253804,2037132789929), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102)⟩,⟨powerIntervalFromScaled (785583753104266599/1000000000000000000:ℚ) (7021741148488,7025390986001), powerIntervalFromScaled (813154308599019341/1000000000000000000:ℚ) (7385721926826,7389012110929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1664143153238,1678016709683), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1800762167913,1815111545892)⟩,⟨powerIntervalFromScaled (821262970925266599/1000000000000000000:ℚ) (7493876650862,7497054830219), powerIntervalFromScaled (848951318655619341/1000000000000000000:ℚ) (7866925073658,7869699542108)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1493062218225,1506265812994), powerIntervalFromScaled (88383587167/205579776000:ℚ) (1614823528774,1628512724537)⟩,⟨powerIntervalFromScaled (851308489369831053/1000000000000000000:ℚ) (7898948334872,7901686919627), powerIntervalFromScaled (219199397646078721/250000000000000000:ℚ) (8247852863189,8250188293604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2295609273266,2311302431276)⟩,⟨powerIntervalFromScaled (783029518695931053/1000000000000000000:ℚ) (6988317299019,6991998795485), powerIntervalFromScaled (202612628192628721/250000000000000000:ℚ) (7349769367209,7353096270382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1800762167913,1815111545892), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1943186003948,1957980168349)⟩,⟨powerIntervalFromScaled (818361744988631053/1000000000000000000:ℚ) (7455122272068,7458340850563), powerIntervalFromScaled (211506898903878721/250000000000000000:ℚ) (7827262365402,7830081012551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (88383587167/205579776000:ℚ) (1614823528774,1628512724537), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1741725293092,1755875187123)⟩,⟨powerIntervalFromScaled (424688963109405499/500000000000000000:ℚ) (7872717674681,7875485666381), powerIntervalFromScaled (34991299088823221/40000000000000000:ℚ) (8220095330818,8222463640327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2295609273266,2311302431276), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172)⟩,⟨powerIntervalFromScaled (389715270356955499/500000000000000000:ℚ) (6941308308803,6945033934532), powerIntervalFromScaled (32268156110855221/40000000000000000:ℚ) (7300042597240,7303419861537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1943186003948,1957980168349), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2091447489636,2106653183696)⟩,⟨powerIntervalFromScaled (407150063280755499/500000000000000000:ℚ) (7400974740447,7404249268842), powerIntervalFromScaled (33677849188127221/40000000000000000:ℚ) (7772001833339,7774881540720)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1741725293092,1755875187123), powerIntervalFromScaled (9783459871/20557977600:ℚ) (2011064925620,2026053787915)⟩,⟨powerIntervalFromScaled (104073728763432743/125000000000000000:ℚ) (7645789056927,7648806053423), powerIntervalFromScaled (440350502431237381/500000000000000000:ℚ) (8301705546151,8303976796784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799)⟩,⟨powerIntervalFromScaled (94931099727382743/125000000000000000:ℚ) (6682152847564,6686113273650), powerIntervalFromScaled (405468582394187381/500000000000000000:ℚ) (7356236301800,7359556619173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2091447489636,2106653183696), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2405610071844,2421530432517)⟩,⟨powerIntervalFromScaled (99130270705907743/125000000000000000:ℚ) (7119628603917,7123184382932), powerIntervalFromScaled (422864392604037381/500000000000000000:ℚ) (7823212342303,7826035484032)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (2011064925620,2026053787915), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2301302656854,2317008164583)⟩,⟨powerIntervalFromScaled (6577945193770287/8000000000000000:ℚ) (7506984214469,7510148663302), powerIntervalFromScaled (217530900449245163/250000000000000000:ℚ) (8156034697085,8158478361110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611)⟩,⟨powerIntervalFromScaled (5968831120147887/8000000000000000:ℚ) (6510827513134,6514935093917), powerIntervalFromScaled (199282751831345163/250000000000000000:ℚ) (7173474597899,7176977792913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2405610071844,2421530432517), powerIntervalFromScaled (882523/1606092:ℚ) (2743494701221,2759971322826)⟩,⟨powerIntervalFromScaled (6223574667175887/8000000000000000:ℚ) (6921957822620,6925701477806), powerIntervalFromScaled (207667271793645163/250000000000000000:ℚ) (7619960544712,7623005261019)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2301302656854,2317008164583), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2945301392322,2962016513150)⟩,⟨powerIntervalFromScaled (193560073032978061/250000000000000000:ℚ) (6873692181676,6877480460846), powerIntervalFromScaled (108403716207858599/125000000000000000:ℚ) (8116323469302,8118813475147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3760247559641,3777313481168)⟩,⟨powerIntervalFromScaled (173177648832528061/250000000000000000:ℚ) (5839691316236,5844309854962), powerIntervalFromScaled (98900279207833599/125000000000000000:ℚ) (7095440577389,7099019783173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2743494701221,2759971322826), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3491347625750,3508398086146)⟩,⟨powerIntervalFromScaled (179900533708078061/250000000000000000:ℚ) (6174813030573,6179189827092), powerIntervalFromScaled (102876315653271099/125000000000000000:ℚ) (7517251125088,7520404795588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2945301392322,2962016513150), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3675281525911,3692352497097)⟩,⟨powerIntervalFromScaled (363806377581929441/500000000000000000:ℚ) (6275782543489,6280081200387), powerIntervalFromScaled (656421282404133/800000000000000:ℚ) (7484034258583,7487222725986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3760247559641,3777313481168), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496)⟩,⟨powerIntervalFromScaled (320765038161979441/500000000000000000:ℚ) (5218558068944,5223548640204), powerIntervalFromScaled (591225589018613/800000000000000:ℚ) (6420611147845,6424793567161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3491347625750,3508398086146), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4336735389061,4353541866291)⟩,⟨powerIntervalFromScaled (330746909122229441/500000000000000000:ℚ) (5458199599809,5463058838003), powerIntervalFromScaled (612737583729893/800000000000000:ℚ) (6765764444710,6769650702585)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3675281525911,3692352497097), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5398769385929,5414198230173)⟩,⟨powerIntervalFromScaled (573371467619583307/1000000000000000000:ℚ) (4426706872431,4432012007228), powerIntervalFromScaled (380080923704562769/500000000000000000:ℚ) (6691346848355,6695299193674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (337017596202312769/500000000000000000:ℚ) (5610480377759,5615248084496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4336735389061,4353541866291), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (347008230547062769/500000000000000000:ℚ) (5855827431336,5860434964813)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5398769385929,5414198230173), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15938211989400,15972804586675)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (841895844952718801/1000000000000000000:ℚ) (7771320415185,7774200871908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (749140894977918801/1000000000000000000:ℚ) (6549693088594,6553767861368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (749140894977918801/1000000000000000000:ℚ) (6549693088594,6553767861368)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15938211989400,15972804586675), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19513181363735,19573948631522)⟩,⟨powerIntervalFromScaled (5561361281641787/100000000000000000:ℚ) (145058911908,145964228864), powerIntervalFromScaled (288688578796863229/500000000000000000:ℚ) (4472090401547,4477382803856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271)⟩,⟨powerIntervalFromScaled (13563731058921787/100000000000000000:ℚ) (535592636960,537901629406), powerIntervalFromScaled (322250733484313229/500000000000000000:ℚ) (5254009396693,5258981540523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22485821832821,22570727118522)⟩,⟨powerIntervalFromScaled (30199277692641787/100000000000000000:ℚ) (1730352116312,1734819200865), powerIntervalFromScaled (438527503146863229/500000000000000000:ℚ) (8251400820187,8253732038115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19513181363735,19573948631522), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23477453720642,23570834104367)⟩,⟨powerIntervalFromScaled (216092936435294543/1000000000000000000:ℚ) (1059671048946,1063172656129), powerIntervalFromScaled (820800744725480397/1000000000000000000:ℚ) (7487697993716,7490882633712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898)⟩,⟨powerIntervalFromScaled (282693835068594543/1000000000000000000:ℚ) (1570777363922,1575056449968), powerIntervalFromScaled (870072273378580397/1000000000000000000:ℚ) (8155329805811,8157774294902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22485821832821,22570727118522), powerIntervalFromScaled (79676453/50190375:ℚ) (27010059188801,27135175289079)⟩,⟨powerIntervalFromScaled (513356983343894543/1000000000000000000:ℚ) (3764704191898,3770113422599), powerIntervalFromScaled (1177234863196680397/1000000000000000000:ℚ) (12696093517863,12700555112685)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23477453720642,23570834104367), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25607174199164,25719410634586)⟩,⟨powerIntervalFromScaled (249216512398699/500000000000000:ℚ) (3605444496779,3610854280638), powerIntervalFromScaled (209615280443399853/250000000000000000:ℚ) (7724912961626,7727844244907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007)⟩,⟨powerIntervalFromScaled (273639901132899/500000000000000:ℚ) (4134722432228,4140092821196), powerIntervalFromScaled (219281756253924853/250000000000000000:ℚ) (8252393539908,8254723578779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27010059188801,27135175289079), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29439124107261,29587340545516)⟩,⟨powerIntervalFromScaled (425846785806649/500000000000000:ℚ) (7904183779564,7906916479589), powerIntervalFromScaled (306313528216649853/250000000000000000:ℚ) (13460823123394,13466712746580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25607174199164,25719410634586), powerIntervalFromScaled (41369943763/25697472000:ℚ) (27836090344241,27968951294342)⟩,⟨powerIntervalFromScaled (117352225343877127/200000000000000000:ℚ) (4578981943846,4584241695608), powerIntervalFromScaled (474539799848369913/500000000000000000:ℚ) (9262873350048,9263915833137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936)⟩,⟨powerIntervalFromScaled (125015748418437127/200000000000000000:ℚ) (5023664759088,5028750250841), powerIntervalFromScaled (488002696378069913/500000000000000000:ℚ) (9650421266216,9650925976650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29439124107261,29587340545516), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31980390772074,32153781982769)⟩,⟨powerIntervalFromScaled (193991223505817127/200000000000000000:ℚ) (9562914354446,9563542521990), powerIntervalFromScaled (683781334269719913/500000000000000000:ℚ) (15808321969494,15818981203897)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (27836090344241,27968951294342), powerIntervalFromScaled (56210037411/34263296000:ℚ) (28987928593957,29131780580932)⟩,⟨powerIntervalFromScaled (371667389893084473/500000000000000000:ℚ) (6475454344528,6479591489142), powerIntervalFromScaled (940351041925672417/1000000000000000000:ℚ) (9138328356639,9139538655764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581)⟩,⟨powerIntervalFromScaled (385004005202234473/500000000000000000:ℚ) (6818711770043,6822550274818), powerIntervalFromScaled (960978005990572417/1000000000000000000:ℚ) (9433507331536,9434315912771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31980390772074,32153781982769), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33293303754552,33480077918822)⟩,⟨powerIntervalFromScaled (578882411284734473/500000000000000000:ℚ) (12390082995936,12393991965111), powerIntervalFromScaled (1375180775714672417/1000000000000000000:ℚ) (15937318504264,15948255489014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (56210037411/34263296000:ℚ) (28987928593957,29131780580932), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30164781566331,30320085260522)⟩,⟨powerIntervalFromScaled (789517722915792653/1000000000000000000:ℚ) (7073318669686,7076919195156), powerIntervalFromScaled (31019755562399811/31250000000000000:ℚ) (9892238045814,9892395570918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751)⟩,⟨powerIntervalFromScaled (809947473846692653/1000000000000000000:ℚ) (7343086571358,7346420271383), powerIntervalFromScaled (7864630760310109/7812500000000000:ℚ) (10097770280776,10097914889824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33293303754552,33480077918822), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34634509344144,34835206062052)⟩,⟨powerIntervalFromScaled (1220055238975292653/1000000000000000000:ℚ) (13377347251282,13383077812277), powerIntervalFromScaled (45129508067181061/31250000000000000:ℚ) (17120023792257,17133577601494)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30164781566331,30320085260522), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31366718813024,31533940894758)⟩,⟨powerIntervalFromScaled (835505537652757883/1000000000000000000:ℚ) (7685049988050,7688024603518), powerIntervalFromScaled (1044752249145023361/1000000000000000000:ℚ) (10661437745356,10662442864543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934)⟩,⟨powerIntervalFromScaled (849409360828957883/1000000000000000000:ℚ) (7873144556460,7875912070612), powerIntervalFromScaled (1051917566062623361/1000000000000000000:ℚ) (10768579631534,10769753358261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34634509344144,34835206062052), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36004085609951,36219251282127)⟩,⟨powerIntervalFromScaled (1282478315434057883/1000000000000000000:ℚ) (14390410838588,14398122321550), powerIntervalFromScaled (1513283287881923361/1000000000000000000:ℚ) (18332286735814,18348647887009)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31366718813024,31533940894758), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (440645940651087231/500000000000000000:ℚ) (8309867146956,8312128626042), powerIntervalFromScaled (548351960229322269/500000000000000000:ℚ) (11445882981197,11448158316766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (444193083476737231/500000000000000000:ℚ) (8408056903208,8410199904709), powerIntervalFromScaled (548351960229322269/500000000000000000:ℚ) (11445882981197,11448158316766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36004085609951,36219251282127), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (672514280497437231/500000000000000000:ℚ) (15428703251902,15438554162159), powerIntervalFromScaled (791295723768222269/500000000000000000:ℚ) (19573531607367,19592889789213)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T9Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T9Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1511391296023,1524670852146)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (461763727/1070728000:ℚ) (1625697787187,1639428225970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1511391296023,1524670852146), powerIntervalFromScaled (772306339/1511616000:ℚ) (2344401215006,2360198100979)⟩,⟨powerIntervalFromScaled (284134989963894543/1000000000000000000:ℚ) (1582523503714,1586817213325), powerIntervalFromScaled (567958204686480397/1000000000000000000:ℚ) (4365609898517,4370931093269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696), powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502)⟩,⟨powerIntervalFromScaled (366956478311594543/1000000000000000000:ℚ) (2302023236336,2306998039808), powerIntervalFromScaled (635621796445880397/1000000000000000000:ℚ) (5148293893542,5153319939980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1625697787187,1639428225970), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2562400244070,2578604359384)⟩,⟨powerIntervalFromScaled (262294364123394543/1000000000000000000:ℚ) (1407531886952,1411593901663), powerIntervalFromScaled (556527555570080397/1000000000000000000:ℚ) (4237487018766,4242837790696)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2344401215006,2360198100979), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2835029779469,2851622814030)⟩,⟨powerIntervalFromScaled (43201013247341787/100000000000000000:ℚ) (2923857666960,2929146708452), powerIntervalFromScaled (567822275659295433/1000000000000000000:ℚ) (4364079203471,4369400784521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1943611621698,1958407040807)⟩,⟨powerIntervalFromScaled (52133170979571787/100000000000000000:ℚ) (3850696796154,3856101583934), powerIntervalFromScaled (650395020348495433/1000000000000000000:ℚ) (5324549702961,5329484137392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2562400244070,2578604359384), powerIntervalFromScaled (499341369/856582400:ℚ) (3117147446973,3134014934702)⟩,⟨powerIntervalFromScaled (40377092040621787/100000000000000000:ℚ) (2648146651377,2653323160516), powerIntervalFromScaled (546022372752895433/1000000000000000000:ℚ) (4120811364301,4126184122418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2835029779469,2851622814030), powerIntervalFromScaled (51813019/85658240:ℚ) (3376032842976,3393047702570)⟩,⟨powerIntervalFromScaled (230539918135729061/500000000000000000:ℚ) (3216569466415,3221936162520), powerIntervalFromScaled (295929658247313229/500000000000000000:ℚ) (4637389764016,4642630120286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1943611621698,1958407040807), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (278130488181729061/500000000000000000:ℚ) (4234513493127,4239864884564), powerIntervalFromScaled (340500566135863229/500000000000000000:ℚ) (5695635331378,5700349196558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3117147446973,3134014934702), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (212806578712429061/500000000000000000:ℚ) (2860644587983,2865911343560), powerIntervalFromScaled (281823774872113229/500000000000000000:ℚ) (4317150766807,4322483806932)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3376032842976,3393047702570), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3665631672032,3682702645571)⟩,⟨powerIntervalFromScaled (505336951897281199/1000000000000000000:ℚ) (3678847458104,3684258244560), powerIntervalFromScaled (570592593085341439/1000000000000000000:ℚ) (4395309339531,4400622883331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2687680642452,2704079361428)⟩,⟨powerIntervalFromScaled (603199280311581199/1000000000000000000:ℚ) (4768146227744,4773339265521), powerIntervalFromScaled (665668096533841439/1000000000000000000:ℚ) (5508737044046,5513566589096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4059674942352,4076653517633)⟩,⟨powerIntervalFromScaled (465941864691081199/1000000000000000000:ℚ) (3266385382051,3271761291742), powerIntervalFromScaled (535131298280341439/1000000000000000000:ℚ) (4000947400090,4006337687941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3665631672032,3682702645571), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3968066938413,3985083451560)⟩,⟨powerIntervalFromScaled (508018140257739571/1000000000000000000:ℚ) (3707480347843,3712890939395), powerIntervalFromScaled (143005532084286877/250000000000000000:ℚ) (4411452298027,4416761559373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2687680642452,2704079361428), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796)⟩,⟨powerIntervalFromScaled (608391860734139571/1000000000000000000:ℚ) (4828403756583,4833573206049), powerIntervalFromScaled (167454307823786877/250000000000000000:ℚ) (5559116365030,5563915632008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4059674942352,4076653517633), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4403683155063,4420435557260)⟩,⟨powerIntervalFromScaled (464482929687739571/1000000000000000000:ℚ) (3251411748739,3256785007195), powerIntervalFromScaled (133154450326286877/250000000000000000:ℚ) (3973444537160,3978838108535)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3968066938413,3985083451560), powerIntervalFromScaled (27284947057/41115955200:ℚ) (4124121956014,4141068096493)⟩,⟨powerIntervalFromScaled (130727179572899551/250000000000000000:ℚ) (3867774778268,3873178345763), powerIntervalFromScaled (278032538629823193/500000000000000000:ℚ) (4232328782618,4237680627264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3108558645573,3125419580898)⟩,⟨powerIntervalFromScaled (156118392462774551/250000000000000000:ℚ) (5016540508230,5021629261908), powerIntervalFromScaled (328205298746473193/500000000000000000:ℚ) (5396857759009,5401752114373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4403683155063,4420435557260), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4581332813646,4597919090347)⟩,⟨powerIntervalFromScaled (119305904726549551/250000000000000000:ℚ) (3382908639716,3388301768390), powerIntervalFromScaled (256251727797323193/500000000000000000:ℚ) (3755537067694,3760946602900)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (27284947057/41115955200:ℚ) (4124121956014,4141068096493), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4283414259834,4300260388728)⟩,⟨powerIntervalFromScaled (52133044068838957/100000000000000000:ℚ) (3850683062207,3856087850923), powerIntervalFromScaled (110829040713227413/200000000000000000:ℚ) (4210936877439,4216293072066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3108558645573,3125419580898), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644)⟩,⟨powerIntervalFromScaled (62404292439678957/100000000000000000:ℚ) (5011472788848,5016563853797), powerIntervalFromScaled (131140306922047413/200000000000000000:ℚ) (5388318639359,5393217802282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4581332813646,4597919090347), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4762760969430,4779144704825)⟩,⟨powerIntervalFromScaled (47344200907868957/100000000000000000:ℚ) (3343706033178,3349094037616), powerIntervalFromScaled (101684823560587413/200000000000000000:ℚ) (3711821994118,3717232527679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4283414259834,4300260388728), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4445952950763,4462668781496)⟩,⟨powerIntervalFromScaled (259416251637087971/500000000000000000:ℚ) (3823681199749,3829087690382), powerIntervalFromScaled (275652185866614879/500000000000000000:ℚ) (4179346543434,4184708869596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3407479563536,3424505914763)⟩,⟨powerIntervalFromScaled (311324394973737971/500000000000000000:ℚ) (4995078148931,5000176639492), powerIntervalFromScaled (327014046790514879/500000000000000000:ℚ) (5368182712745,5373093133518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4762760969430,4779144704825), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4947978508755,4964122507372)⟩,⟨powerIntervalFromScaled (234343565343287971/500000000000000000:ℚ) (3294620282122,3300000916943), powerIntervalFromScaled (251684850386814879/500000000000000000:ℚ) (3657883707459,3663294429069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4445952950763,4462668781496), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4611746997676,4628301603961)⟩,⟨powerIntervalFromScaled (128854362459130433/250000000000000000:ℚ) (3786863384630,3792271743928), powerIntervalFromScaled (27377270427141061/50000000000000000:ℚ) (4137662764278,4143032643675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3407479563536,3424505914763), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503)⟩,⟨powerIntervalFromScaled (155073347170580433/250000000000000000:ℚ) (4967418055363,4972528894662), powerIntervalFromScaled (32569637363276061/50000000000000000:ℚ) (5336521085978,5341448983997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4947978508755,4964122507372), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5136996156198,5152862452714)⟩,⟨powerIntervalFromScaled (115740341240305433/250000000000000000:ℚ) (3235818609221,3241188999001), powerIntervalFromScaled (24867142637181061/50000000000000000:ℚ) (3593896727546,3599306154857)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4611746997676,4628301603961), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4780805241561,4797167065115)⟩,⟨powerIntervalFromScaled (511087948489206601/1000000000000000000:ℚ) (3740349779919,3745759747190), powerIntervalFromScaled (542871281783362821/1000000000000000000:ℚ) (4086015992978,4091394374292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3721186437611,3738255796660)⟩,⟨powerIntervalFromScaled (616979075334706601/1000000000000000000:ℚ) (4928579889020,4933707685271), powerIntervalFromScaled (647798118696962821/1000000000000000000:ℚ) (5293430423635,5298381664097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5136996156198,5152862452714), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5329824479740,5345374348505)⟩,⟨powerIntervalFromScaled (456267220150206601/1000000000000000000:ℚ) (3167499849314,3172856361132), powerIntervalFromScaled (490346365931162821/1000000000000000000:ℚ) (3520066351789,3525472203039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4780805241561,4797167065115), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4953136399445,4969273257491)⟩,⟨powerIntervalFromScaled (505846799765366599/1000000000000000000:ℚ) (3684286786695,3689697561249), powerIntervalFromScaled (537285109823319341/1000000000000000000:ℚ) (4024562419390,4029949666117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3721186437611,3738255796660), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156)⟩,⟨powerIntervalFromScaled (612708344898866599/1000000000000000000:ℚ) (4878677070418,4883825994001), powerIntervalFromScaled (643246990218319341/1000000000000000000:ℚ) (5239033082389,5244013053839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5329824479740,5345374348505), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5526473895694,5541667859981)⟩,⟨powerIntervalFromScaled (448607339516366599/1000000000000000000:ℚ) (3089895260531,3095233377473), powerIntervalFromScaled (482383186005419341/1000000000000000000:ℚ) (3436629405856,3442028473459)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4953136399445,4969273257491), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5307651727807,5323239644795)⟩,⟨powerIntervalFromScaled (481835797344031053/1000000000000000000:ℚ) (3430917332399,3436315827508), powerIntervalFromScaled (21638047606139221/40000000000000000:ℚ) (4064859696443,4070241284153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156), powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921)⟩,⟨powerIntervalFromScaled (590502684831431053/1000000000000000000:ℚ) (4621824464112,4627070095355), powerIntervalFromScaled (25916133264683221/40000000000000000:ℚ) (5294690088738,5299640654123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5526473895694,5541667859981), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5931276939658,5945637705167)⟩,⟨powerIntervalFromScaled (419595991306831053/1000000000000000000:ℚ) (2801586540237,2806830619833), powerIntervalFromScaled (19344697621143221/40000000000000000:ℚ) (3449520078758,3454920387085)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5307651727807,5323239644795), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5675360377855,5690263307352)⟩,⟨powerIntervalFromScaled (58271109770470243/125000000000000000:ℚ) (3268717275042,3274093588527), powerIntervalFromScaled (262054180695487381/500000000000000000:ℚ) (3880782193385,3886184757078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396)⟩,⟨powerIntervalFromScaled (72057317932420243/125000000000000000:ℚ) (4461669736713,4466965122673), powerIntervalFromScaled (316452703144387381/500000000000000000:ℚ) (5116090872226,5121132707798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5931276939658,5945637705167), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6351485757977,6364846624817)⟩,⟨powerIntervalFromScaled (49838818302157743/125000000000000000:ℚ) (2599663458905,2604815934258), powerIntervalFromScaled (230872920102937381/500000000000000000:ℚ) (3223378908309,3228746930367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5675360377855,5690263307352), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6056327984008,6070405133571)⟩,⟨powerIntervalFromScaled (3575227618579887/8000000000000000:ℚ) (3072715928402,3078049588405), powerIntervalFromScaled (125923514143370163/250000000000000000:ℚ) (3661337542994,3666748287410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (4469049079335087/8000000000000000:ℚ) (4260974369540,4266320140509), powerIntervalFromScaled (153538283681220163/250000000000000000:ℚ) (4895541165382,4900683032730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6351485757977,6364846624817), powerIntervalFromScaled (536919011/642436800:ℚ) (6787178672169,6799367239437)⟩,⟨powerIntervalFromScaled (2992057933887087/8000000000000000:ℚ) (2367116057399,2372134314052), powerIntervalFromScaled (109020379640320163/250000000000000000:ℚ) (2964317667615,2969619915971)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6056327984008,6070405133571), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (261028600799712769/500000000000000000:ℚ) (3858550423313,3863954663716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (316996542456612769/500000000000000000:ℚ) (5128977687861,5134013240663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6787178672169,6799367239437), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224486066391662769/500000000000000000:ℚ) (3093577214889,3098916268763)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (5005348887/4282912000:ℚ) (13981207686349,14003017742945)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (545223548589/2000000000000:ℚ) (1489385832577,1493559983893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (464434620531/1000000000000:ℚ) (3250916306238,3256289475242)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (13981207686349,14003017742945), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16510297907263,16548846328782)⟩,⟨powerIntervalFromScaled (133545423635606601/1000000000000000000:ℚ) (523533924466,525808528399), powerIntervalFromScaled (117683681809295163/250000000000000000:ℚ) (3315729857509,3321113792488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819)⟩,⟨powerIntervalFromScaled (25427577736606601/1000000000000000000:ℚ) (46087842887,46453695002), powerIntervalFromScaled (92773453610220163/250000000000000000:ℚ) (2340149391700,2345149970160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310), powerIntervalFromScaled (574496653/428291200:ℚ) (18803078370230,18858382478406)⟩,⟨powerIntervalFromScaled (324124961519806601/1000000000000000000:ℚ) (1919273587431,1923935363484), powerIntervalFromScaled (175422085549895163/250000000000000000:ℚ) (5950910964266,5955452328035)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16510297907263,16548846328782), powerIntervalFromScaled (263954041/201548800:ℚ) (17859463630955,17907703399581)⟩,⟨powerIntervalFromScaled (83166329666799551/250000000000000000:ℚ) (1993817695763,1998548606112), powerIntervalFromScaled (26376552178861061/50000000000000000:ℚ) (3917969536804,3923368877997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16928551334946,16970050813211)⟩,⟨powerIntervalFromScaled (58425663710449551/250000000000000000:ℚ) (1188553759628,1192280104247), powerIntervalFromScaled (21688289247011061/50000000000000000:ℚ) (2941283072694,2946577902403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18803078370230,18858382478406), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20360007987592,20427448324340)⟩,⟨powerIntervalFromScaled (140485841240974551/250000000000000000:ℚ) (4298040237002,4303377729259), powerIntervalFromScaled (38975276802656061/50000000000000000:ℚ) (6942286851998,6946011563881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (17859463630955,17907703399581), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707)⟩,⟨powerIntervalFromScaled (404173579549881199/1000000000000000000:ℚ) (2652016708228,2657195079237), powerIntervalFromScaled (153909025852761877/250000000000000000:ℚ) (4912870097976,4918004625689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16928551334946,16970050813211), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (311082349948981199/1000000000000000000:ℚ) (1807188484348,1811738236569), powerIntervalFromScaled (132158257050236877/250000000000000000:ℚ) (3929966505157,3935364695840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20360007987592,20427448324340), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (654228015213581199/1000000000000000000:ℚ) (5370587040330,5375496122686), powerIntervalFromScaled (222402537217936877/250000000000000000:ℚ) (8425034649761,8427156994360)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707), powerIntervalFromScaled (47286884907/34263296000:ℚ) (19989865367268,20054368220289)⟩,⟨powerIntervalFromScaled (509400129286220279/1000000000000000000:ℚ) (3722266353185,3727676716681), powerIntervalFromScaled (312709558235213229/500000000000000000:ℚ) (5027673148106,5032756798043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19163439538564,19221500660172)⟩,⟨powerIntervalFromScaled (423054429330920279/1000000000000000000:ℚ) (2835483070998,2840740386893), powerIntervalFromScaled (271066180229363229/500000000000000000:ℚ) (4077870151388,4083249786369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (443741869/302323200:ℚ) (22820055942563,22907795320333)⟩,⟨powerIntervalFromScaled (781190050831220279/1000000000000000000:ℚ) (6964278024728,6967982146051), powerIntervalFromScaled (455380913237413229/500000000000000000:ℚ) (8720137641145,8721892996321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (19989865367268,20054368220289), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20728590220443,20798987008945)⟩,⟨powerIntervalFromScaled (271995571627629061/500000000000000000:ℚ) (4098371136938,4103747571231), powerIntervalFromScaled (166144465774371557/250000000000000000:ℚ) (5495523467214,5500360841872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19163439538564,19221500660172), powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247)⟩,⟨powerIntervalFromScaled (230674280192429061/500000000000000000:ℚ) (3219316439415,3224683672966), powerIntervalFromScaled (146308086481921557/250000000000000000:ℚ) (4561513204752,4566778545340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22820055942563,22907795320333), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23673490458949,23768569823378)⟩,⟨powerIntervalFromScaled (413505100392379061/500000000000000000:ℚ) (7570835807483,7573932890618), powerIntervalFromScaled (240384036135196557/250000000000000000:ℚ) (9441535796332,9442333260068)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20728590220443,20798987008945), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21103334055247,21176768221009)⟩,⟨powerIntervalFromScaled (119600715305335853/200000000000000000:ℚ) (4708093456674,4713308889515), powerIntervalFromScaled (664559219260795433/1000000000000000000:ℚ) (5495297592432,5500135100525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20336612249664,20403865975759)⟩,⟨powerIntervalFromScaled (103857134002955853/200000000000000000:ℚ) (3828575299483,3833981502378), powerIntervalFromScaled (587268994735795433/1000000000000000000:ℚ) (4584789828079,4590047700000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23673490458949,23768569823378), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24106498065350,24205357054159)⟩,⟨powerIntervalFromScaled (178498720075455853/200000000000000000:ℚ) (8465073699603,8467147129808), powerIntervalFromScaled (967418102575795433/1000000000000000000:ℚ) (9526275661678,9526955171653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21103334055247,21176768221009), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21481671492018,21558203815591)⟩,⟨powerIntervalFromScaled (307495455112312349/500000000000000000:ℚ) (4905328433862,4910466166886), powerIntervalFromScaled (682862079179214591/1000000000000000000:ℚ) (5718453258663,5723152377744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20336612249664,20403865975759), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20735964455613,20806420709306)⟩,⟨powerIntervalFromScaled (269159364833162349/500000000000000000:ℚ) (4035910985300,4041296698052), powerIntervalFromScaled (607683768550714591/1000000000000000000:ℚ) (4820172531308,4825345268416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24106498065350,24205357054159), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24543706328317,24646418633818)⟩,⟨powerIntervalFromScaled (457653655617462349/500000000000000000:ℚ) (8783974888416,8785648909814), powerIntervalFromScaled (991683561001914591/1000000000000000000:ℚ) (9878390504916,9878568147662)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21481671492018,21558203815591), powerIntervalFromScaled (295794799127/205579776000:ℚ) (21863606988552,21943298628299)⟩,⟨powerIntervalFromScaled (631708092965996311/1000000000000000000:ℚ) (5101917010878,5106965701629), powerIntervalFromScaled (700898941859819423/1000000000000000000:ℚ) (5941104895538,5945653187265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20735964455613,20806420709306), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21139473409089,21213202150436)⟩,⟨powerIntervalFromScaled (557137389325496311/1000000000000000000:ℚ) (4244291827124,4249641169800), powerIntervalFromScaled (627889294073519423/1000000000000000000:ℚ) (5056793364833,5061863493607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24543706328317,24646418633818), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24985120518840,25091760283614)⟩,⟨powerIntervalFromScaled (937911576595896311/1000000000000000000:ℚ) (9103616225254,9104872854143), powerIntervalFromScaled (1015745107391319423/1000000000000000000:ℚ) (10231182276446,10231526459720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (21863606988552,21943298628299), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22249144971566,22332057461420)⟩,⟨powerIntervalFromScaled (64815311273161787/100000000000000000:ℚ) (5297680982297,5302629943047), powerIntervalFromScaled (718667585153036969/1000000000000000000:ℚ) (6163067445956,6167453175618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21139473409089,21213202150436), powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636)⟩,⟨powerIntervalFromScaled (57573975478531787/100000000000000000:ℚ) (4453521255347,4458818949475), powerIntervalFromScaled (647883475574636969/1000000000000000000:ℚ) (5294452354341,5299403047166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24985120518840,25091760283614), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25430745870735,25541387684934)⟩,⟨powerIntervalFromScaled (96030446576041787/100000000000000000:ℚ) (9423821775134,9424643755196), powerIntervalFromScaled (1039600607504436969/1000000000000000000:ℚ) (10584615853353,10585501055266)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22249144971566,22332057461420), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22638289837166,22724485084423)⟩,⟨powerIntervalFromScaled (166081001850285821/250000000000000000:ℚ) (5492448194613,5497287384812), powerIntervalFromScaled (736165842731080397/1000000000000000000:ℚ) (6384161694599,6388373823850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21958983888142,22039469376089)⟩,⟨powerIntervalFromScaled (148530995137085821/250000000000000000:ℚ) (4663410346458,4668641713242), powerIntervalFromScaled (667664271897680397/1000000000000000000:ℚ) (5532956684269,5537771757355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25430745870735,25541387684934), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25880587581219,25995306479898)⟩,⟨powerIntervalFromScaled (245621024329510821/250000000000000000:ℚ) (9744420311946,9744791108912), powerIntervalFromScaled (1063247982278580397/1000000000000000000:ℚ) (10938691780469,10940136432276)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (83/128:ℚ) (3923152091933,3940183643819)⟩ ![
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22638289837166,22724485084423), powerIntervalFromScaled (201221029313/137053184000:ℚ) (22834216216462,22922076173736)⟩,⟨powerIntervalFromScaled (691808414386775189/1000000000000000000:ℚ) (5828551649112,5833177747182), powerIntervalFromScaled (183385148826294163/250000000000000000:ℚ) (6350833637312,6355072664823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21958983888142,22039469376089), powerIntervalFromScaled (49615595537/34263296000:ℚ) (22166468163078,22248687298946)⟩,⟨powerIntervalFromScaled (623877819484375189/1000000000000000000:ℚ) (5009530310088,5014622258963), powerIntervalFromScaled (166550426956544163/250000000000000000:ℚ) (5515208058171,5520033751878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25880587581219,25995306479898), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26107091185188,26223876902567)⟩,⟨powerIntervalFromScaled (1016038188792075189/1000000000000000000:ℚ) (10235501360715,10235852048046), powerIntervalFromScaled (265930167047069163/250000000000000000:ℚ) (10945806888415,10947262957329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3923152091933,3940183643819), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (22834216216462,22922076173736), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23031045951304,23120586234445)⟩,⟨powerIntervalFromScaled (699811500302216649/1000000000000000000:ℚ) (5927604917403,5932162707927), powerIntervalFromScaled (741958685189307523/1000000000000000000:ℚ) (6457898606142,6462050318048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (22166468163078,22248687298946), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403)⟩,⟨powerIntervalFromScaled (633036694963816649/1000000000000000000:ℚ) (5117645834130,5122686914132), powerIntervalFromScaled (675796777585107523/1000000000000000000:ℚ) (5631976344118,5636730637436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26107091185188,26223876902567), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26334650811453,26453522271948)⟩,⟨powerIntervalFromScaled (1027098997174816649/1000000000000000000:ℚ) (10398923238738,10399521984973), powerIntervalFromScaled (1075252288939607523/1000000000000000000:ℚ) (11119839341516,11121576780249)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302)⟩ ![
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23031045951304,23120586234445), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23228779582800,23320015853720)⟩,⟨powerIntervalFromScaled (353872581294095381/500000000000000000:ℚ) (6026320379086,6030807676257), powerIntervalFromScaled (750307822156907861/1000000000000000000:ℚ) (6564646164768,6568708224717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22584569501676,22670309694687)⟩,⟨powerIntervalFromScaled (321070107404145381/500000000000000000:ℚ) (5225831344490,5230818163903), powerIntervalFromScaled (685337206253607861/1000000000000000000:ℚ) (5748846769367,5753526039016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26334650811453,26453522271948), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26563267099617,26684243282521)⟩,⟨powerIntervalFromScaled (519052824301545381/500000000000000000:ℚ) (10562355782890,10563206390654), powerIntervalFromScaled (1086730565037007861/1000000000000000000:ℚ) (11293926982438,11295949897815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23228779582800,23320015853720), powerIntervalFromScaled (814542909/548212736:ℚ) (23427417650224,23520365616767)⟩,⟨powerIntervalFromScaled (357804585749279051/500000000000000000:ℚ) (6124678443750,6129093140656), powerIntervalFromScaled (151717551218919481/200000000000000000:ℚ) (6671055999248,6675026153804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22584569501676,22670309694687), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22795187927327,22882715645331)⟩,⟨powerIntervalFromScaled (325594081693079051/500000000000000000:ℚ) (5334065658618,5338994900527), powerIntervalFromScaled (138964551790199481/200000000000000000:ℚ) (5865797620455,5870398321353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26563267099617,26684243282521), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26792940687092,26916040626423)⟩,⟨powerIntervalFromScaled (524528961590129051/500000000000000000:ℚ) (10725779181521,10726885364460), powerIntervalFromScaled (219631051412039481/200000000000000000:ℚ) (11468049340685,11470361747206)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005)⟩ ![
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23427417650224,23520365616767), powerIntervalFromScaled (613321879687/411159552000:ℚ) (23626960691038,23721636106845)⟩,⟨powerIntervalFromScaled (144680659985683431/200000000000000000:ℚ) (6222659828022,6226999896083), powerIntervalFromScaled (383399119883061727/500000000000000000:ℚ) (6777108099012,6780984177116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22795187927327,22882715645331), powerIntervalFromScaled (151445394359/102789888000:ℚ) (23006852427699,23096185745193)⟩,⟨powerIntervalFromScaled (132036065527743431/200000000000000000:ℚ) (5442327951803,5447196373817), powerIntervalFromScaled (352126601800461727/500000000000000000:ℚ) (5982807533107,5987326198107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26792940687092,26916040626423), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27023672209125,27148914993458)⟩,⟨powerIntervalFromScaled (211991120723043431/200000000000000000:ℚ) (10889173865920,10890539249078), powerIntervalFromScaled (554763064213711727/500000000000000000:ℚ) (11642186186940,11644792007134)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (23626960691038,23721636106845), powerIntervalFromScaled (76967072203/51394944000:ℚ) (23827409240898,23923827905280)⟩,⟨powerIntervalFromScaled (182781830838880457/250000000000000000:ℚ) (6320245548386,6324509036785), powerIntervalFromScaled (154987805749265001/200000000000000000:ℚ) (6882782749916,6886562662336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (23006852427699,23096185745193), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472)⟩,⟨powerIntervalFromScaled (167279124255405457/250000000000000000:ℚ) (5550597745735,5555402179697), powerIntervalFromScaled (142725662173105001/200000000000000000:ℚ) (6099855481377,6104288720992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27023672209125,27148914993458), powerIntervalFromScaled (819326371/513949440:ℚ) (27255462298805,27382867071123)⟩,⟨powerIntervalFromScaled (267699618791055457/250000000000000000:ℚ) (11052520504871,11054148625081), powerIntervalFromScaled (224168589066125001/200000000000000000:ℚ) (11816317527743,11819220592525)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790)⟩ ![
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (23827409240898,23923827905280), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24028763833673,24126941591479)⟩,⟨powerIntervalFromScaled (73878101978325649/100000000000000000:ℚ) (6417416914331,6421601949438), powerIntervalFromScaled (39150494067986021/50000000000000000:ℚ) (6988060527638,6991742266409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23433322349213,23526321318738)⟩,⟨powerIntervalFromScaled (67799646344915649/100000000000000000:ℚ) (5658854897703,5663592249388), powerIntervalFromScaled (36147392704281021/50000000000000000:ℚ) (6216920767411,6221265269523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27255462298805,27382867071123), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27488311587085,27617897544617)⟩,⟨powerIntervalFromScaled (108158632557395649/100000000000000000:ℚ) (11215799999427,11217694305699), powerIntervalFromScaled (56605273833676021/50000000000000000:ℚ) (11990423600399,11993627649433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24028763833673,24126941591479), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24231025001454,24330977742942)⟩,⟨powerIntervalFromScaled (186591042421199561/250000000000000000:ℚ) (6514155521818,6518260306603), powerIntervalFromScaled (791010558618895093/1000000000000000000:ℚ) (7092922291349,7096503929210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23433322349213,23526321318738), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947)⟩,⟨powerIntervalFromScaled (171705005309699561/250000000000000000:ℚ) (5767079590351,5771746839148), powerIntervalFromScaled (732211609219395093/1000000000000000000:ℚ) (6333983011700,6338235541263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27488311587085,27617897544617), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27722220702793,27854007096861)⟩,⟨powerIntervalFromScaled (273079736256499561/250000000000000000:ℚ) (11378993477877,11381157331796), powerIntervalFromScaled (1143313494010795093/1000000000000000000:ℚ) (12164484868063,12167993550132)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495)⟩ ![
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24231025001454,24330977742942), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24434193274568,24535936935278)⟩,⟨powerIntervalFromScaled (150775311190022669/200000000000000000:ℚ) (6610443247054,6614466060492), powerIntervalFromScaled (798940824166672187/1000000000000000000:ℚ) (7197349177696,7200828867516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23863984634989,23960722241460)⟩,⟨powerIntervalFromScaled (139117393411702669/200000000000000000:ℚ) (5875252321975,5879846520563), powerIntervalFromScaled (741419354784872187/1000000000000000000:ℚ) (6451022143859,6455179542582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27722220702793,27854007096861), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27957190272652,28091196408516)⟩,⟨powerIntervalFromScaled (220599225216802669/200000000000000000:ℚ) (11542082290935,11544518967057), powerIntervalFromScaled (1154466771490472187/1000000000000000000:ℚ) (12338482015042,12342298888419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24434193274568,24535936935278), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24638269181592,24741819742218)⟩,⟨powerIntervalFromScaled (380658981916952347/500000000000000000:ℚ) (6706262240539,6710201437014), powerIntervalFromScaled (806800444219336599/1000000000000000000:ℚ) (7301322595045,7304698569237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23863984634989,23960722241460), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068)⟩,⟨powerIntervalFromScaled (352148549938002347/500000000000000000:ℚ) (5983353897337,5987872171344), powerIntervalFromScaled (750570871804336599/1000000000000000000:ℚ) (6568018393868,6572077579896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27957190272652,28091196408516), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28193220921293,28329466157996)⟩,⟨powerIntervalFromScaled (556808831821152347/500000000000000000:ℚ) (11705048007101,11707760693358), powerIntervalFromScaled (1165565085797136599/1000000000000000000:ℚ) (12512395942260,12516524475088)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (185/256:ℚ) (4957841155533,4973971478671)⟩ ![
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24638269181592,24741819742218), powerIntervalFromScaled (1253205436681/822319104000:ℚ) (24740647662524,24845107679945)⟩,⟨powerIntervalFromScaled (775227128480950001/1000000000000000000:ℚ) (6886532039833,6890308496356), powerIntervalFromScaled (804237281943363229/1000000000000000000:ℚ) (7267363005154,7270773095320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068), powerIntervalFromScaled (12401478401/8223191040:ℚ) (24189735796187,24289325550268)⟩,⟨powerIntervalFromScaled (719489168484050001/1000000000000000000:ℚ) (6173392872468,6177770750837), powerIntervalFromScaled (748659068975663229/1000000000000000000:ℚ) (6543522099201,6547602103827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28193220921293,28329466157996), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28311634344785,28449006408316)⟩,⟨powerIntervalFromScaled (1130722302451050001/1000000000000000000:ℚ) (11968997902227,11972164709552), powerIntervalFromScaled (1164627154780463229/1000000000000000000:ℚ) (12497668502274,12501770504209)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4957841155533,4973971478671), powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754)⟩ ![
    ⟨⟨powerIntervalFromScaled (1253205436681/822319104000:ℚ) (24740647662524,24845107679945), powerIntervalFromScaled (627810067309/411159552000:ℚ) (24843253249363,24948626735628)⟩,⟨powerIntervalFromScaled (389463014499394587/500000000000000000:ℚ) (6934726551290,6938458318350), powerIntervalFromScaled (808081884294499123/1000000000000000000:ℚ) (7318319355178,7321678167190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12401478401/8223191040:ℚ) (24189735796187,24289325550268), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24298844615117,24399394298008)⟩,⟨powerIntervalFromScaled (361917421182544587/500000000000000000:ℚ) (6228099233292,6232435091641), powerIntervalFromScaled (753158640532499123/1000000000000000000:ℚ) (6601222215476,6605252968584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28311634344785,28449006408316), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28430313271268,28568817021489)⟩,⟨powerIntervalFromScaled (568012348612444587/500000000000000000:ℚ) (12051199072749,12054509067292), powerIntervalFromScaled (1170100912880599123/1000000000000000000:ℚ) (12583695123361,12587952459675)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754), powerIntervalFromScaled (187/256:ℚ) (5074339787457,5090301759609)⟩ ![
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (24843253249363,24948626735628), powerIntervalFromScaled (83868988837/54821273600:ℚ) (24946086007693,25052376980460)⟩,⟨powerIntervalFromScaled (782607085806952679/1000000000000000000:ℚ) (6982794365668,6986481070869), powerIntervalFromScaled (50744292171089799/62500000000000000:ℚ) (7369151728774,7372458868352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24298844615117,24399394298008), powerIntervalFromScaled (103778754633/68526592000:ℚ) (24408216120878,24509730350797)⟩,⟨powerIntervalFromScaled (728166222382352679/1000000000000000000:ℚ) (6282777876417,6287071030863), powerIntervalFromScaled (47352750735696049/62500000000000000:ℚ) (6658900032393,6662880812825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28430313271268,28568817021489), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28549257778241,28688898081692)⟩,⟨powerIntervalFromScaled (1141313087997452679/1000000000000000000:ℚ) (12133360260069,12136814198306), powerIntervalFromScaled (73472549053789799/62500000000000000:ℚ) (12669689313469,12674102792317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5074339787457,5090301759609), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (83868988837/54821273600:ℚ) (24946086007693,25052376980460), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25049146002993,25156358485521)⟩,⟨powerIntervalFromScaled (393135136416614107/500000000000000000:ℚ) (7030733342705,7034374622918), powerIntervalFromScaled (815717625060361567/1000000000000000000:ℚ) (7419857907939,7423112990451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103778754633/68526592000:ℚ) (24408216120878,24509730350797), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987)⟩,⟨powerIntervalFromScaled (366241642075864107/500000000000000000:ℚ) (6337426506370,6341676282080), powerIntervalFromScaled (762115156306961567/1000000000000000000:ℚ) (6716553190426,6720483286384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28549257778241,28688898081692), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28668467943071,28809249672965)⟩,⟨powerIntervalFromScaled (573293724944014107/500000000000000000:ℚ) (12215479232325,12219077860003), powerIntervalFromScaled (1181006743804761567/1000000000000000000:ℚ) (12755648769822,12760219188293)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (189/256:ℚ) (5192292764599,5208071687755)⟩ ![
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25049146002993,25156358485521), powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25152433300633,25260571321775)⟩,⟨powerIntervalFromScaled (157983112828571281/200000000000000000:ℚ) (7078541357983,7082136859308), powerIntervalFromScaled (51219294199950089/62500000000000000:ℚ) (7470435690478,7473638340905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987), powerIntervalFromScaled (312635567773/205579776000:ℚ) (24627747522023,24731204728772)⟩,⟨powerIntervalFromScaled (147357200684471281/200000000000000000:ℚ) (6392042844836,6396248576000), powerIntervalFromScaled (47910752993681339/62500000000000000:ℚ) (6774179347068,6778058056099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28668467943071,28809249672965), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28787943843001,28929871879213)⟩,⟨powerIntervalFromScaled (230369551630131281/200000000000000000:ℚ) (12297553770251,12301297822413), powerIntervalFromScaled (74152422683937589/62500000000000000:ℚ) (12841571202233,12846299346375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5192292764599,5208071687755), powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25152433300633,25260571321775), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25255947965879,25365015560072)⟩,⟨powerIntervalFromScaled (793542933936439271/1000000000000000000:ℚ) (7126216302766,7129765680491), powerIntervalFromScaled (823281893236135369/1000000000000000000:ℚ) (7520882889862,7524032742757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (24627747522023,24731204728772), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24737907581610,24842343232194)⟩,⟨powerIntervalFromScaled (741074356075439271/1000000000000000000:ℚ) (6446624630429,6450785660242), powerIntervalFromScaled (771014660448335369/1000000000000000000:ℚ) (6831776176625,6835602805594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28787943843001,28929871879213), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28907685555145,29050764784202)⟩,⟨powerIntervalFromScaled (1157093988173239271/1000000000000000000:ℚ) (12379581667062,12383471868072), powerIntervalFromScaled (1191856815649135369/1000000000000000000:ℚ) (12927454332979,12932340977822)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841), powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311)⟩ ![
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25255947965879,25365015560072), powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25359690063890,25469691271150)⟩,⟨powerIntervalFromScaled (797152356549650841/1000000000000000000:ℚ) (7173756083873,7177259002435), powerIntervalFromScaled (165407431079575281/200000000000000000:ℚ) (7571197335076,7574294034530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24737907581610,24842343232194), powerIntervalFromScaled (313934871647/205579776000:ℚ) (24848330656432,24953749397136)⟩,⟨powerIntervalFromScaled (745348318122750841/1000000000000000000:ℚ) (6501169618473,6505285299107), powerIntervalFromScaled (155088593599295281/200000000000000000:ℚ) (6889341369979,6893115235046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28907685555145,29050764784202), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29027693156492,29171928471563)⟩,⟨powerIntervalFromScaled (1162326115476250841/1000000000000000000:ℚ) (12461560728334,12465597791907), powerIntervalFromScaled (239452175087835281/200000000000000000:ℚ) (13013295896681,13018341806264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25359690063890,25469691271150), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25463659659718,25574598525632)⟩,⟨powerIntervalFromScaled (800743806450794543/1000000000000000000:ℚ) (7221158623511,7224614756458), powerIntervalFromScaled (830774466054582141/1000000000000000000:ℚ) (7621376870486,7624420070083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (24848330656432,24953749397136), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329)⟩,⟨powerIntervalFromScaled (749607865704994543/1000000000000000000:ℚ) (6555675580784,6559745273365), powerIntervalFromScaled (779856944724282141/1000000000000000000:ℚ) (6946872634400,6950593060999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29027693156492,29171928471563), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29147966723904,29293363024793)⟩,⟨powerIntervalFromScaled (1167544115710994543/1000000000000000000:ℚ) (12543488771887,12547673401110), powerIntervalFromScaled (1202650915970682141/1000000000000000000:ℚ) (13099093640198,13104299567595)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25463659659718,25574598525632), powerIntervalFromScaled (424174340059/274106368000:ℚ) (25567856818311,25679737394028)⟩,⟨powerIntervalFromScaled (80431725824012659/100000000000000000:ℚ) (7268421859150,7271830889099), powerIntervalFromScaled (208623449429449853/250000000000000000:ℚ) (7671419355690,7674408718474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329), powerIntervalFromScaled (105078058507/68526592000:ℚ) (25069966178597,25177365066347)⟩,⟨powerIntervalFromScaled (75385297509122659/100000000000000000:ℚ) (6610140305466,6614163380049), powerIntervalFromScaled (196064141237424853/250000000000000000:ℚ) (7004367693318,7008034016133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29147966723904,29293363024793), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29268506334116,29415068527251)⟩,⟨powerIntervalFromScaled (117274796465872659/100000000000000000:ℚ) (12625363627671,12629696515035), powerIntervalFromScaled (302006727760024853/250000000000000000:ℚ) (13184845322500,13190212009841)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (424174340059/274106368000:ℚ) (25567856818311,25679737394028), powerIntervalFromScaled (637468859057/411159552000:ℚ) (25672281604514,25785107946737)⟩,⟨powerIntervalFromScaled (403936343324063069/500000000000000000:ℚ) (7315543743374,7318905361975), powerIntervalFromScaled (419097561519824679/500000000000000000:ℚ) (7721322665388,7724257863821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (25069966178597,25177365066347), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25181178788987,25289574747613)⟩,⟨powerIntervalFromScaled (379041811338363069/500000000000000000:ℚ) (6664561596697,6668537432245), powerIntervalFromScaled (394320901563624679/500000000000000000:ℚ) (7061824286140,7065435849081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29268506334116,29415068527251), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29389312063741,29537045062165)⟩,⟨powerIntervalFromScaled (588968819114313069/500000000000000000:ℚ) (12707183137648,12711664965069), powerIntervalFromScaled (606694417291224679/500000000000000000:ℚ) (13270548714574,13276076893073)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912)⟩ ![
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (25672281604514,25785107946737), powerIntervalFromScaled (1277352416051/822319104000:ℚ) (25776934083064,25890710254044)⟩,⟨powerIntervalFromScaled (50713129158432417/62500000000000000:ℚ) (7362522243760,7365836151651), powerIntervalFromScaled (210469603702793549/250000000000000000:ℚ) (7771084689250,7773965405176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25181178788987,25289574747613), powerIntervalFromScaled (3723923287/2418585600:ℚ) (25292654740711,25402052444396)⟩,⟨powerIntervalFromScaled (47643736561388667/62500000000000000:ℚ) (6718937274536,6722865258891), powerIntervalFromScaled (198253158461593549/250000000000000000:ℚ) (7119240168050,7122796324230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29389312063741,29537045062165), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29510383989264,29659292712627)⟩,⟨powerIntervalFromScaled (73944569528601167/62500000000000000:ℚ) (12788945155695,12793576594544), powerIntervalFromScaled (304684165167368549/250000000000000000:ℚ) (13356201599301,13361891989282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (1277352416051/822319104000:ℚ) (25776934083064,25890710254044), powerIntervalFromScaled (106647259499/68526592000:ℚ) (25881814318596,25996544386123)⟩,⟨powerIntervalFromScaled (162985874577526679/200000000000000000:ℚ) (7409355342725,7412621249496), powerIntervalFromScaled (845543645960720147/1000000000000000000:ℚ) (7820703331782,7823529256384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (25292654740711,25402052444396), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813)⟩,⟨powerIntervalFromScaled (153300287730466679/200000000000000000:ℚ) (6773265174722,6777144704583), powerIntervalFromScaled (797369031829720147/1000000000000000000:ℚ) (7176613109808,7180113221520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29510383989264,29659292712627), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29631722187049,29781811561595)⟩,⟨powerIntervalFromScaled (237654872701526679/200000000000000000:ℚ) (12870647547473,12875429258603), powerIntervalFromScaled (1224070363507920147/1000000000000000000:ℚ) (13441801771352,13447655082271)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992)⟩ ![
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (25881814318596,25996544386123), powerIntervalFromScaled (3016898381/1934868480:ℚ) (25986922375640,26102610413038)⟩,⟨powerIntervalFromScaled (102303822602569019/125000000000000000:ℚ) (7456041037413,7459258661566), powerIntervalFromScaled (212297697388283821/250000000000000000:ℚ) (7870176512201,7872947345964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25516396992687,25627812236828)⟩,⟨powerIntervalFromScaled (96336070056806519/125000000000000000:ℚ) (6827543148486,6831373629383), powerIntervalFromScaled (200427742983033821/250000000000000000:ℚ) (7233940897573,7237384336266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29631722187049,29781811561595), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29753326733331,29904601691897)⟩,⟨powerIntervalFromScaled (149177670958231519/125000000000000000:ℚ) (12952288190347,12957220824117), powerIntervalFromScaled (307347479359758821/250000000000000000:ℚ) (13527347037092,13533363967565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (3016898381/1934868480:ℚ) (25986922375640,26102610413038), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26092258318625,26208908404739)⟩,⟨powerIntervalFromScaled (410956832786502563/500000000000000000:ℚ) (7502577339563,7505746408469), powerIntervalFromScaled (213204954696891307/250000000000000000:ℚ) (7919502164306,7922217616976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25516396992687,25627812236828), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25628663454852,25741094508257)⟩,⟨powerIntervalFromScaled (387430563638852563/500000000000000000:ℚ) (6881769062365,6885549908633), powerIntervalFromScaled (201509607284841307/250000000000000000:ℚ) (7291221332720,7294607478972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29753326733331,29904601691897), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29875197704228,30027663186225)⟩,⟨powerIntervalFromScaled (599277050671052563/500000000000000000:ℚ) (13033864973257,13038949169561), powerIntervalFromScaled (308673824234041307/250000000000000000:ℚ) (13612835214457,13619016452286)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310)⟩ ![
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26092258318625,26208908404739), powerIntervalFromScaled (429003735933/274106368000:ℚ) (26197822211874,26315438431069)⟩,⟨powerIntervalFromScaled (82537860250841761/100000000000000000:ℚ) (7548962275384,7552082525241), powerIntervalFromScaled (214107676749312749/250000000000000000:ℚ) (7968678236364,7971338026912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25628663454852,25741094508257), powerIntervalFromScaled (106377362381/68526592000:ℚ) (25741193582175,25854645146761)⟩,⟨powerIntervalFromScaled (77901911613111761/100000000000000000:ℚ) (6935940798011,6939671432766), powerIntervalFromScaled (202587844641612749/250000000000000000:ℚ) (7348452231654,7351780475149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29875197704228,30027663186225), powerIntervalFromScaled (342672542951/205579776000:ℚ) (29997335175730,30150996127141)⟩,⟨powerIntervalFromScaled (120367254106871761/100000000000000000:ℚ) (13115375796632,13120612184925), powerIntervalFromScaled (309996619151112749/250000000000000000:ℚ) (13698264132876,13704610355074)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003735933/274106368000:ℚ) (26197822211874,26315438431069), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26303614119609,26422200561758)⟩,⟨powerIntervalFromScaled (51801585444563789/62500000000000000:ℚ) (7595193885430,7598265061229), powerIntervalFromScaled (860023427646899159/1000000000000000000:ℚ) (8017702690977,8020306547553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (25741193582175,25854645146761), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853)⟩,⟨powerIntervalFromScaled (48947656508945039/62500000000000000:ℚ) (6990056252024,6993736107138), powerIntervalFromScaled (814649795456399159/1000000000000000000:ℚ) (7405631425637,7408901165142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (29997335175730,30150996127141), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30119739223706,30274600597075)⟩,⟨powerIntervalFromScaled (75548541468663789/62500000000000000:ℚ) (13196818572279,13202207771604), powerIntervalFromScaled (1245263431178599159/1000000000000000000:ℚ) (13783631633150,13790143505965)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980)⟩ ![
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26303614119609,26422200561758), powerIntervalFromScaled (1291840603673/822319104000:ℚ) (26409634105949,26529194866428)⟩,⟨powerIntervalFromScaled (41612696749732969/50000000000000000:ℚ) (7641270224487,7644292079965), powerIntervalFromScaled (172719590866568707/200000000000000000:ℚ) (8066573504983,8069121164881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853), powerIntervalFromScaled (320431391017/205579776000:ℚ) (25967045154576,26082551874899)⟩,⟨powerIntervalFromScaled (39364563427992969/50000000000000000:ℚ) (7044113335770,7047741851843), powerIntervalFromScaled (163786731035988707/200000000000000000:ℚ) (7462756760630,7465967403970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30119739223706,30274600597075), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30242409923904,30398476678325)⟩,⟨powerIntervalFromScaled (60693322270217969/50000000000000000:ℚ) (13278191223288,13283733842305), powerIntervalFromScaled (250105227104508707/200000000000000000:ℚ) (13868935567370,13875613746315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (1291840603673/822319104000:ℚ) (26409634105949,26529194866428), powerIntervalFromScaled (43141843387/27410636800:ℚ) (26515882234911,26636421414591)⟩,⟨powerIntervalFromScaled (83566428188169113/100000000000000000:ℚ) (7687189361452,7690161659055), powerIntervalFromScaled (867154260780364271/1000000000000000000:ℚ) (8115288669319,8117779878936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (25967045154576,26082551874899), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26080366760448,26196908139111)⟩,⟨powerIntervalFromScaled (79140538674439113/100000000000000000:ℚ) (7098109975214,7101686601549), powerIntervalFromScaled (823202933232364271/1000000000000000000:ℚ) (7519826097101,7522977061131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30242409923904,30398476678325), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30365347351948,30522624453058)⟩,⟨powerIntervalFromScaled (121894186367719113/100000000000000000:ℚ) (13359491683935,13365188320945), powerIntervalFromScaled (1255774564627064271/1000000000000000000:ℚ) (13954173798807,13961018928680)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (203/256:ℚ) (6058890682602,6072961894399)⟩ ![
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (26515882234911,26636421414591), powerIntervalFromScaled (1296669999547/822319104000:ℚ) (26622358570412,26743880275649)⟩,⟨powerIntervalFromScaled (839056383621619169/1000000000000000000:ℚ) (7732949379220,7735871890058), powerIntervalFromScaled (435346160421787537/500000000000000000:ℚ) (8163846188928,8166280703723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26080366760448,26196908139111), powerIntervalFromScaled (321730694891/205579776000:ℚ) (26193952353065,26311533119556)⟩,⟨powerIntervalFromScaled (795504836175319169/1000000000000000000:ℚ) (7152044110751,7155568305328), powerIntervalFromScaled (413728802617137537/500000000000000000:ℚ) (7576837309889,7579928020473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30365347351948,30522624453058), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30488551583342,30647044003313)⟩,⟨powerIntervalFromScaled (1224002895325319169/1000000000000000000:ℚ) (13440717899582,13446569142555), powerIntervalFromScaled (630504346804987537/500000000000000000:ℚ) (14039344201834,14046356916750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6058890682602,6072961894399), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1296669999547/822319104000:ℚ) (26622358570412,26743880275649), powerIntervalFromScaled (324771174371/205579776000:ℚ) (26729063176265,26851571518896)⟩,⟨powerIntervalFromScaled (210607554045125863/250000000000000000:ℚ) (7778548374575,7781420878383), powerIntervalFromScaled (437106054251627531/500000000000000000:ℚ) (8212244082634,8214621667087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (26193952353065,26311533119556), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153)⟩,⟨powerIntervalFromScaled (199897398611450863/250000000000000000:ℚ) (7205913697045,7209384926496), powerIntervalFromScaled (415848823464477531/500000000000000000:ℚ) (7633788288024,7636818180006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30488551583342,30647044003313), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30612022693470,30771735410998)⟩,⟨powerIntervalFromScaled (307262379368375863/250000000000000000:ℚ) (13521867826587,13527874253192), powerIntervalFromScaled (633114248856727531/500000000000000000:ℚ) (14124444661813,14131625585227)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (205/256:ℚ) (6188565826552,6202330090589)⟩ ![
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (26729063176265,26851571518896), powerIntervalFromScaled (433833131807/274106368000:ℚ) (26835996116183,26959495213519)⟩,⟨powerIntervalFromScaled (845785755640869059/1000000000000000000:ℚ) (7823984458071,7826806743169), powerIntervalFromScaled (877713597866610457/1000000000000000000:ℚ) (8260480383047,8262800810618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26421915818600,26541589576673)⟩,⟨powerIntervalFromScaled (803659639262169059/1000000000000000000:ℚ) (7259716702865,7263134442447), powerIntervalFromScaled (835923034182010457/1000000000000000000:ℚ) (7690676934581,7693645451762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30612022693470,30771735410998), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30735760757593,30896698757891)⟩,⟨powerIntervalFromScaled (1234081707361369059/1000000000000000000:ℚ) (13602939432212,13609101609841), powerIntervalFromScaled (1271433952303810457/1000000000000000000:ℚ) (14209473075022,14216822819754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6188565826552,6202330090589), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (433833131807/274106368000:ℚ) (26835996116183,26959495213519), powerIntervalFromScaled (651957046679/411159552000:ℚ) (26943157453780,27067651428595)⟩,⟨powerIntervalFromScaled (849122978201204043/1000000000000000000:ℚ) (7869255753930,7872027617181), powerIntervalFromScaled (110149595395632189/125000000000000000:ℚ) (8308553136443,8310816189534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26421915818600,26541589576673), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26536293851209,26657021226739)⟩,⟨powerIntervalFromScaled (807714948442904043/1000000000000000000:ℚ) (7313451110933,7316814844498), powerIntervalFromScaled (105016717872432189/125000000000000000:ℚ) (7747501166520,7750407761632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30735760757593,30896698757891), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30859765850856,31021934125641)⟩,⟨powerIntervalFromScaled (1239099442342204043/1000000000000000000:ℚ) (13683930694521,13690249180317), powerIntervalFromScaled (159578129108707189/125000000000000000:ℚ) (14294427348548,14301946516812)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (26943157453780,27067651428595), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27158165575961,27284661695880)⟩,⟨powerIntervalFromScaled (422501699055599/500000000000000:ℚ) (7813383343625,7816217380447), powerIntervalFromScaled (895523725032445897/1000000000000000000:ℚ) (8507214306163,8509235954327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26536293851209,26657021226739), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279)⟩,⟨powerIntervalFromScaled (402158518927049/500000000000000:ℚ) (7268418941260,7271827974132), powerIntervalFromScaled (855926735672345897/1000000000000000000:ℚ) (7961808935511,7964476528215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30859765850856,31021934125641), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31108577424767,31273221249669)⟩,⟨powerIntervalFromScaled (618332118909399/500000000000000:ℚ) (13644605055437,13650847556610), powerIntervalFromScaled (1294379680411345897/1000000000000000000:ℚ) (14586197748628,14594304435294)⟩⟩])

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27158165575961,27284661695880), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27374088049710,27502602871230)⟩,⟨powerIntervalFromScaled (106437942035207873/125000000000000000:ℚ) (7901599987439,7904335592328), powerIntervalFromScaled (451222378692769913/500000000000000000:ℚ) (8603715357635,8605617274250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853)⟩,⟨powerIntervalFromScaled (101533908764620373/125000000000000000:ℚ) (7373973979380,7377276190222), powerIntervalFromScaled (432164201123919913/500000000000000000:ℚ) (8076571760781,8079107870015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31108577424767,31273221249669), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31358458013960,31525597433719)⟩,⟨powerIntervalFromScaled (155818090145282873/125000000000000000:ℚ) (13804384905920,13810937167245), powerIntervalFromScaled (652372106817219913/500000000000000000:ℚ) (14757383093912,14765838502922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27374088049710,27502602871230), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27590925380344,27721475503418)⟩,⟨powerIntervalFromScaled (857929912451078061/1000000000000000000:ℚ) (7989124032110,7991760548894), powerIntervalFromScaled (11366151420200441/12500000000000000:ℚ) (8699528492698,8701309959349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226)⟩,⟨powerIntervalFromScaled (820166091209178061/1000000000000000000:ℚ) (7479217107221,7482410602965), powerIntervalFromScaled (10908387624960441/12500000000000000:ℚ) (8191042445981,8193445021558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31358458013960,31525597433719), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31609408215293,31779063326391)⟩,⟨powerIntervalFromScaled (1256366908876078061/1000000000000000000:ℚ) (13963804266238,13970668307088), powerIntervalFromScaled (16438136198916691/12500000000000000:ℚ) (14928238405048,14937044784483)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27590925380344,27721475503418), powerIntervalFromScaled (12972859577/8061952000:ℚ) (27808678071604,27941280139527)⟩,⟨powerIntervalFromScaled (864282342101980233/1000000000000000000:ℚ) (8075941180636,8078478018896), powerIntervalFromScaled (229016398202570571/250000000000000000:ℚ) (8794638649421,8796299017817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868)⟩,⟨powerIntervalFromScaled (828001329415980233/1000000000000000000:ℚ) (7584132881186,7587215835746), powerIntervalFromScaled (220238592961095571/250000000000000000:ℚ) (8305204917237,8307471979659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31609408215293,31779063326391), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31861428623746,32033619574264)⟩,⟨powerIntervalFromScaled (1266130625596880233/1000000000000000000:ℚ) (14122847518678,14130025278221), powerIntervalFromScaled (331324884070995571/250000000000000000:ℚ) (15098747388697,15107906902604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (27808678071604,27941280139527), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28027346625663,28162017324959)⟩,⟨powerIntervalFromScaled (870560642436346507/1000000000000000000:ℚ) (8162037343389,8164473977776), powerIntervalFromScaled (922764995923590079/1000000000000000000:ℚ) (8889030972454,8890569663768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968)⟩,⟨powerIntervalFromScaled (835776814685446507/1000000000000000000:ℚ) (7688706064548,7691676718376), powerIntervalFromScaled (889178302524490079/1000000000000000000:ℚ) (8419043305481,8421172945516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31861428623746,32033619574264), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32114519832430,32289266821913)⟩,⟨powerIntervalFromScaled (1275835697650546507/1000000000000000000:ℚ) (14281499208491,14288992546137), powerIntervalFromScaled (1335489945618990079/1000000000000000000:ℚ) (15268893914418,15278408643234)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28027346625663,28162017324959), powerIntervalFromScaled (666445234301/411159552000:ℚ) (28246931543138,28383687603445)⟩,⟨powerIntervalFromScaled (35070585293792743/40000000000000000:ℚ) (8247398635233,8249734604791), powerIntervalFromScaled (37175605029837217/40000000000000000:ℚ) (8982690810206,8984107314402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452)⟩,⟨powerIntervalFromScaled (33739695143956743/40000000000000000:ℚ) (7792921623310,7795778282959), powerIntervalFromScaled (35893704741865217/40000000000000000:ℚ) (8532541942440,8534532320683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32114519832430,32289266821913), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32368682432598,32546005711918)⟩,⟨powerIntervalFromScaled (51419278120860743/40000000000000000:ℚ) (14439744041386,14447554737234), powerIntervalFromScaled (53824877463729217/40000000000000000:ℚ) (15438662012183,15448533953172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (666445234301/411159552000:ℚ) (28246931543138,28383687603445), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28467433323105,28606291517058)⟩,⟨powerIntervalFromScaled (882894132375763649/1000000000000000000:ℚ) (8332011372745,8334246280221), powerIntervalFromScaled (58496299179302691/62500000000000000:ℚ) (9075603712122,9076897587283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998)⟩,⟨powerIntervalFromScaled (851147854339963649/1000000000000000000:ℚ) (7896764722217,7899505759885), powerIntervalFromScaled (56590446135177691/62500000000000000:ℚ) (8645685356772,8647534703217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32368682432598,32546005711918), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32623917013663,32803836884879)⟩,⟨powerIntervalFromScaled (1295069221321763649/1000000000000000000:ℚ) (14597566881086,14605696636376), powerIntervalFromScaled (84730957728183941/62500000000000000:ℚ) (15608035869994,15618266937674)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28467433323105,28606291517058), powerIntervalFromScaled (26850985207/16446382080:ℚ) (28688852463101,28829829606225)⟩,⟨powerIntervalFromScaled (2222372411766099/2500000000000000:ℚ) (8415862071556,8417995582716), powerIntervalFromScaled (942416785653143287/1000000000000000000:ℚ) (9167755426069,9168926297719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053)⟩,⟨powerIntervalFromScaled (2146857691664349/2500000000000000:ℚ) (8000220720934,8002844574015), powerIntervalFromScaled (913491681335943287/1000000000000000000:ℚ) (8758458270370,8760164883965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32623917013663,32803836884879), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32880224163205,33062760979432)⟩,⟨powerIntervalFromScaled (3261493334405599/2500000000000000:ℚ) (14754952746989,14763403184554), powerIntervalFromScaled (1365709922973843287/1000000000000000000:ℚ) (15776999831564,15787591858146)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (26850985207/16446382080:ℚ) (28688852463101,28829829606225), powerIntervalFromScaled (42105583007/25697472000:ℚ) (28911189459140,29054302409736)⟩,⟨powerIntervalFromScaled (178985790622617127/200000000000000000:ℚ) (8498937443771,8500969286708), powerIntervalFromScaled (948817930197457311/1000000000000000000:ℚ) (9259131895821,9260179456245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851)⟩,⟨powerIntervalFromScaled (173255576375737127/200000000000000000:ℚ) (8103275170379,8105780341009), powerIntervalFromScaled (921476069708957311/1000000000000000000:ℚ) (8870845594807,8872407843016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32880224163205,33062760979432), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33137604466986,33322778632256)⟩,⟨powerIntervalFromScaled (262813224624697127/200000000000000000:ℚ) (14911886811882,14920659476599), powerIntervalFromScaled (1375665552449457311/1000000000000000000:ℚ) (15945538394070,15956493129897)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (28911189459140,29054302409736), powerIntervalFromScaled (225368008683/137053184000:ℚ) (29134444805723,29279710464755)⟩,⟨powerIntervalFromScaled (900833922943653433/1000000000000000000:ℚ) (8581224395519,8583154359954), powerIntervalFromScaled (955144030307972417/1000000000000000000:ℚ) (9349719258640,9350643266201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424)⟩,⟨powerIntervalFromScaled (873752107798553433/1000000000000000000:ℚ) (8205913809200,8208298863794), powerIntervalFromScaled (929400126574872417/1000000000000000000:ℚ) (8982832427919,8984248746274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33137604466986,33322778632256), powerIntervalFromScaled (1440852581/822319104:ℚ) (33396058508963,33583890478093)⟩,⟨powerIntervalFromScaled (1323475423728253433/1000000000000000000:ℚ) (15068354399735,15077450758986), powerIntervalFromScaled (1385562031641772417/1000000000000000000:ℚ) (16113636206003,16124955319986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (225368008683/137053184000:ℚ) (29134444805723,29279710464755), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29358618995845,29506054306831)⟩,⟨powerIntervalFromScaled (181332740218122979/200000000000000000:ℚ) (8662710024575,8664537961165), powerIntervalFromScaled (240348724366934033/250000000000000000:ℚ) (9439503842932,9440304121384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623)⟩,⟨powerIntervalFromScaled (176233118747262979/200000000000000000:ℚ) (8308122560390,8310386129186), powerIntervalFromScaled (234315919211734033/250000000000000000:ℚ) (9094404050513,9095672942165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33396058508963,33583890478093), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33655586871296,33846097149757)⟩,⟨powerIntervalFromScaled (266565014282922979/200000000000000000:ℚ) (15224340983578,15233762427702), powerIntervalFromScaled (348849795440084033/250000000000000000:ℚ) (16281278065033,16292963145096)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29358618995845,29506054306831), powerIntervalFromScaled (11389135331/6852659200:ℚ) (29809725871226,29961551486340)⟩,⟨powerIntervalFromScaled (447793822473284473/500000000000000000:ℚ) (8508103969641,8510124521286), powerIntervalFromScaled (990392046451761819/1000000000000000000:ℚ) (9859547381711,9859752353893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473)⟩,⟨powerIntervalFromScaled (435843854725084473/500000000000000000:ℚ) (8177523801041,8179942269478), powerIntervalFromScaled (969530424565061819/1000000000000000000:ℚ) (9556765950200,9557402748016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33655586871296,33846097149757), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34177868876784,34373797492261)⟩,⟨powerIntervalFromScaled (662642216245834473/500000000000000000:ℚ) (15098495652849,15107654643295), powerIntervalFromScaled (1431616647043861819/1000000000000000000:ℚ) (16903192949143,16916257725926)⟩⟩])

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (29809725871226,29961551486340), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30264513999537,30420798200762)⟩,⟨powerIntervalFromScaled (90653412087091849/100000000000000000:ℚ) (8660896163927,8662726383929), powerIntervalFromScaled (31334483500649811/31250000000000000:ℚ) (10039575533445,10039633899442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114)⟩,⟨powerIntervalFromScaled (88587397049181849/100000000000000000:ℚ) (8373244524153,8375429724538), powerIntervalFromScaled (30786578564249811/31250000000000000:ℚ) (9783482080023,9783796836436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34177868876784,34373797492261), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34704455105313,34905884684213)⟩,⟨powerIntervalFromScaled (134334842142671849/100000000000000000:ℚ) (15400516113598,15410307550176), powerIntervalFromScaled (22675189380717093/15625000000000000:ℚ) (17242741292053,17256573672503)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30264513999537,30420798200762), powerIntervalFromScaled (86625863951/51394944000:ℚ) (30722987271589,30883798677422)⟩,⟨powerIntervalFromScaled (917176263473792653/1000000000000000000:ℚ) (8810265491887,8811905818682), powerIntervalFromScaled (507355613466313199/500000000000000000:ℚ) (10215950786629,10216272054442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299)⟩,⟨powerIntervalFromScaled (899813901562592653/1000000000000000000:ℚ) (8566992213286,8568939881572), powerIntervalFromScaled (500283051760163199/500000000000000000:ℚ) (10008282970002,10008295166655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34704455105313,34905884684213), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35235350150794,35442363720028)⟩,⟨powerIntervalFromScaled (1361170374051392653/1000000000000000000:ℚ) (15700338298465,15710766219968), powerIntervalFromScaled (735283865596613199/500000000000000000:ℚ) (17580223767465,17594828856655)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (30722987271589,30883798677422), powerIntervalFromScaled (116306051247/68526592000:ℚ) (31185149555052,31350557118800)⟩,⟨powerIntervalFromScaled (185502552863102583/200000000000000000:ℚ) (8956118810184,8957570126084), powerIntervalFromScaled (1026413871549223361/1000000000000000000:ℚ) (10388776825690,10389360059785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288)⟩,⟨powerIntervalFromScaled (182701258257182583/200000000000000000:ℚ) (8758663502573,8760369854461), powerIntervalFromScaled (1015715857898023361/1000000000000000000:ℚ) (10230751263945,10231094798310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35235350150794,35442363720028), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35770558579548,35983239564480)⟩,⟨powerIntervalFromScaled (275749810447202583/200000000000000000:ℚ) (15997853699739,16008921558246), powerIntervalFromScaled (1489682116117223361/1000000000000000000:ℚ) (17915524689318,17930906958465)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (116306051247/68526592000:ℚ) (31185149555052,31350557118800), powerIntervalFromScaled (10333319167/6046464000:ℚ) (31651004694753,31821077702846)⟩,⟨powerIntervalFromScaled (937542336524857883/1000000000000000000:ℚ) (9098365815495,9099629435132), powerIntervalFromScaled (1037809990075926617/1000000000000000000:ℚ) (10557955158065,10558798935046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314)⟩,⟨powerIntervalFromScaled (926949949048657883/1000000000000000000:ℚ) (8948157645321,8949619368548), powerIntervalFromScaled (1030618465122726617/1000000000000000000:ℚ) (10451094405167,10451773142380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35770558579548,35983239564480), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36310084930667,36528517153082)⟩,⟨powerIntervalFromScaled (1396083238974457883/1000000000000000000:ℚ) (16292955973424,16304666641800), powerIntervalFromScaled (1508553935099526617/1000000000000000000:ℚ) (18248530533799,18264693827508)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (31651004694753,31821077702846), powerIntervalFromScaled (70749509923/41115955200:ℚ) (32120556512967,32295364583294)⟩,⟨powerIntervalFromScaled (236815928527264691/250000000000000000:ℚ) (9236918990768,9237996649455), powerIntervalFromScaled (524449094895872269/500000000000000000:ℚ) (10723390033203,10724492453214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032)⟩,⟨powerIntervalFromScaled (235035926081114691/250000000000000000:ℚ) (9135376436242,9136590682791), powerIntervalFromScaled (522636317682772269/500000000000000000:ℚ) (10669207577686,10670224870948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36310084930667,36528517153082), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36853933716363,37078201392464)⟩,⟨powerIntervalFromScaled (353292934425114691/250000000000000000:ℚ) (16585540887167,16597896666599), powerIntervalFromScaled (763590935354372269/500000000000000000:ℚ) (18579129888136,18596077431685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (70749509923/41115955200:ℚ) (32120556512967,32295364583294), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (478337825648237231/500000000000000000:ℚ) (9371693555531,9372587397546), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (476543203014937231/500000000000000000:ℚ) (9320224139201,9321188517444), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36853933716363,37078201392464), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (715006685818037231/500000000000000000:ℚ) (16875506271185,16888508898755), powerIntervalFromScaled (1545564627393016579/1000000000000000000:ℚ) (18907213402262,18924947808933)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T9Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T9Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T9Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T9Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T9Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T9Pack4Fast.wy smallRowParametersB5T9Pack4Fast.wz smallRowParametersB5T9Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7063393273129/8000000000000:ℚ),(4221217273129/8000000000000:ℚ),(-16597/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (442417719125863229/500000000000000000:ℚ) (8358866623913,8361069190962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (559686231/2141456000:ℚ) (551097713946,558542538916)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465), powerIntervalFromScaled (7463809213/25697472000:ℚ) (692199811469,700810782878)⟩,⟨powerIntervalFromScaled (803526138166581199/1000000000000000000:ℚ) (7257949901766,7261369407187), powerIntervalFromScaled (223922622451461877/250000000000000000:ℚ) (8509535468396,8511554255418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502)⟩,⟨powerIntervalFromScaled (730411933904181199/1000000000000000000:ℚ) (6311187039604,6315457730295), powerIntervalFromScaled (209195824825086877/250000000000000000:ℚ) (7702275561828,7705231489761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (551097713946,558542538916), powerIntervalFromScaled (663312269/2055797760:ℚ) (868706970528,878589340550)⟩,⟨powerIntervalFromScaled (785748282399381199/1000000000000000000:ℚ) (7023895858376,7027543646928), powerIntervalFromScaled (220868881036436877/250000000000000000:ℚ) (8340051236563,8342276475343)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (692199811469,700810782878), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126)⟩,⟨powerIntervalFromScaled (208384591032074551/250000000000000000:ℚ) (7658554363260,7661557612380), powerIntervalFromScaled (46146036123611061/50000000000000000:ℚ) (8891228908765,8892764749225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160)⟩,⟨powerIntervalFromScaled (186579657256224551/250000000000000000:ℚ) (6513573187223,6517678461432), powerIntervalFromScaled (42511701863921061/50000000000000000:ℚ) (7884346281259,7887101252045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (868706970528,878589340550), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1264840937558,1277006637410)⟩,⟨powerIntervalFromScaled (202328716049974551/250000000000000000:ℚ) (7334685188157,7338027420283), powerIntervalFromScaled (45263500328316061/50000000000000000:ℚ) (8643207451514,8645059910019)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647)⟩,⟨powerIntervalFromScaled (868004275436006601/1000000000000000000:ℚ) (8126946160400,8129423797767), powerIntervalFromScaled (912974489307519341/1000000000000000000:ℚ) (8751194036922,8752909909131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102)⟩,⟨powerIntervalFromScaled (773614282590506601/1000000000000000000:ℚ) (6865551033192,6869346790303), powerIntervalFromScaled (826132844327019341/1000000000000000000:ℚ) (7559071294556,7562180849286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1264840937558,1277006637410), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1493062218225,1506265812994)⟩,⟨powerIntervalFromScaled (840178073701306601/1000000000000000000:ℚ) (7748100123249,7751006062403), powerIntervalFromScaled (888881540223619341/1000000000000000000:ℚ) (8414926872978,8417061521811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029)⟩,⟨powerIntervalFromScaled (870257347820631053/1000000000000000000:ℚ) (8157871517139,8160313030772), powerIntervalFromScaled (36586258836491221/40000000000000000:ℚ) (8774825356671,8776511077230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172)⟩,⟨powerIntervalFromScaled (768624857606331053/1000000000000000000:ℚ) (6800774025906,6804628776555), powerIntervalFromScaled (32824461218467221/40000000000000000:ℚ) (7485169200838,7488356482878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1493062218225,1506265812994), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1741725293092,1755875187123)⟩,⟨powerIntervalFromScaled (838572243111231053/1000000000000000000:ℚ) (7726412969726,7729342616550), powerIntervalFromScaled (35478344331019221/40000000000000000:ℚ) (8388269101760,8390436115655)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468)⟩,⟨powerIntervalFromScaled (108549017169020243/125000000000000000:ℚ) (8132267241467,8134738675596), powerIntervalFromScaled (456131416202737381/500000000000000000:ℚ) (8741201570796,8742930164419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799)⟩,⟨powerIntervalFromScaled (94931099727382743/125000000000000000:ℚ) (6682152847564,6686113273650), powerIntervalFromScaled (405468582394187381/500000000000000000:ℚ) (7356236301800,7359556619173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1741725293092,1755875187123), powerIntervalFromScaled (9783459871/20557977600:ℚ) (2011064925620,2026053787915)⟩,⟨powerIntervalFromScaled (104073728763432743/125000000000000000:ℚ) (7645789056927,7648806053423), powerIntervalFromScaled (440350502431237381/500000000000000000:ℚ) (8301705546151,8303976796784)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298)⟩,⟨powerIntervalFromScaled (6899383789198287/8000000000000000:ℚ) (8050498806299,8053064998636), powerIntervalFromScaled (226452678664245163/250000000000000000:ℚ) (8650772158004,8652615112548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611)⟩,⟨powerIntervalFromScaled (5968831120147887/8000000000000000:ℚ) (6510827513134,6514935093917), powerIntervalFromScaled (199282751831345163/250000000000000000:ℚ) (7173474597899,7176977792913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (2011064925620,2026053787915), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2301302656854,2317008164583)⟩,⟨powerIntervalFromScaled (6577945193770287/8000000000000000:ℚ) (7506984214469,7510148663302), powerIntervalFromScaled (217530900449245163/250000000000000000:ℚ) (8156034697085,8158478361110)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557)⟩,⟨powerIntervalFromScaled (205990943022803061/250000000000000000:ℚ) (7530011049164,7533151295442), powerIntervalFromScaled (113413203486933599/125000000000000000:ℚ) (8671697477863,8673514092213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3760247559641,3777313481168)⟩,⟨powerIntervalFromScaled (173177648832528061/250000000000000000:ℚ) (5839691316236,5844309854962), powerIntervalFromScaled (98900279207833599/125000000000000000:ℚ) (7095440577389,7099019783173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2301302656854,2317008164583), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2945301392322,2962016513150)⟩,⟨powerIntervalFromScaled (193560073032978061/250000000000000000:ℚ) (6873692181676,6877480460846), powerIntervalFromScaled (108403716207858599/125000000000000000:ℚ) (8116323469302,8118813475147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307)⟩,⟨powerIntervalFromScaled (393971743371429441/500000000000000000:ℚ) (7052664781548,7056285120228), powerIntervalFromScaled (696143103721813/800000000000000:ℚ) (8156793847459,8159236622809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3760247559641,3777313481168), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496)⟩,⟨powerIntervalFromScaled (320765038161979441/500000000000000000:ℚ) (5218558068944,5223548640204), powerIntervalFromScaled (591225589018613/800000000000000:ℚ) (6420611147845,6424793567161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2945301392322,2962016513150), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3675281525911,3692352497097)⟩,⟨powerIntervalFromScaled (363806377581929441/500000000000000000:ℚ) (6275782543489,6280081200387), powerIntervalFromScaled (656421282404133/800000000000000:ℚ) (7484034258583,7487222725986)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (410234340265312769/500000000000000000:ℚ) (7483260233256,7486449508925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (337017596202312769/500000000000000000:ℚ) (5610480377759,5615248084496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3675281525911,3692352497097), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5398769385929,5414198230173)⟩,⟨powerIntervalFromScaled (573371467619583307/1000000000000000000:ℚ) (4426706872431,4432012007228), powerIntervalFromScaled (380080923704562769/500000000000000000:ℚ) (6691346848355,6695299193674)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202)⟩,⟨powerIntervalFromScaled (1406620850899/5000000000000:ℚ) (1559639685616,1563904786238), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (396027004859/10000000000000:ℚ) (88207147649,88822567013), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5398769385929,5414198230173), powerIntervalFromScaled (4269709643/4282912000:ℚ) (9933535608150,9933842293559)⟩,⟨powerIntervalFromScaled (1343057706441/10000000000000:ℚ) (527906867631,530193988956), powerIntervalFromScaled (161265279490046939/250000000000000000:ℚ) (5260695052063,5265663681267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (536063335624618801/1000000000000000000:ℚ) (4011161114641,4016550112244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123427550420095163/250000000000000000:ℚ) (3555502477357,3560910326139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/4282912000:ℚ) (9933535608150,9933842293559), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15938211989400,15972804586675)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (103282638256620163/250000000000000000:ℚ) (2738566394494,2743784256909)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150246394092013229/500000000000000000:ℚ) (1717774578452,1722227658585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271)⟩,⟨powerIntervalFromScaled (13563731058921787/100000000000000000:ℚ) (535592636960,537901629406), powerIntervalFromScaled (322250733484313229/500000000000000000:ℚ) (5254009396693,5258981540523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15938211989400,15972804586675), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19513181363735,19573948631522)⟩,⟨powerIntervalFromScaled (5561361281641787/100000000000000000:ℚ) (145058911908,145964228864), powerIntervalFromScaled (288688578796863229/500000000000000000:ℚ) (4472090401547,4477382803856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (491168060894380397/1000000000000000000:ℚ) (3528712044032,3534118430795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898)⟩,⟨powerIntervalFromScaled (282693835068594543/1000000000000000000:ℚ) (1570777363922,1575056449968), powerIntervalFromScaled (870072273378580397/1000000000000000000:ℚ) (8155329805811,8157774294902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19513181363735,19573948631522), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23477453720642,23570834104367)⟩,⟨powerIntervalFromScaled (216092936435294543/1000000000000000000:ℚ) (1059671048946,1063172656129), powerIntervalFromScaled (820800744725480397/1000000000000000000:ℚ) (7487697993716,7490882633712)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295)⟩,⟨powerIntervalFromScaled (85757573573799/500000000000000:ℚ) (755377594568,758250818483), powerIntervalFromScaled (120151134061124853/250000000000000000:ℚ) (3418079988898,3423477146336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007)⟩,⟨powerIntervalFromScaled (273639901132899/500000000000000:ℚ) (4134722432228,4140092821196), powerIntervalFromScaled (219281756253924853/250000000000000000:ℚ) (8252393539908,8254723578779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23477453720642,23570834104367), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25607174199164,25719410634586)⟩,⟨powerIntervalFromScaled (249216512398699/500000000000000:ℚ) (3605444496779,3610854280638), powerIntervalFromScaled (209615280443399853/250000000000000000:ℚ) (7724912961626,7727844244907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581)⟩,⟨powerIntervalFromScaled (46399149263077127/200000000000000000:ℚ) (1175856843139,1179561999750), powerIntervalFromScaled (280877952660319913/500000000000000000:ℚ) (4295939730097,4301277704098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936)⟩,⟨powerIntervalFromScaled (125015748418437127/200000000000000000:ℚ) (5023664759088,5028750250841), powerIntervalFromScaled (488002696378069913/500000000000000000:ℚ) (9650421266216,9650925976650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25607174199164,25719410634586), powerIntervalFromScaled (41369943763/25697472000:ℚ) (27836090344241,27968951294342)⟩,⟨powerIntervalFromScaled (117352225343877127/200000000000000000:ℚ) (4578981943846,4584241695608), powerIntervalFromScaled (474539799848369913/500000000000000000:ℚ) (9262873350048,9263915833137)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302)⟩,⟨powerIntervalFromScaled (290505618787592653/1000000000000000000:ℚ) (1634778706802,1639135930579), powerIntervalFromScaled (641140254662672417/1000000000000000000:ℚ) (5213912807327,5218905767008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751)⟩,⟨powerIntervalFromScaled (701007128562492653/1000000000000000000:ℚ) (5942448506020,5946995849895), powerIntervalFromScaled (1073222069207572417/1000000000000000000:ℚ) (11089136781363,11090824287709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (27836090344241,27968951294342), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30164781566331,30320085260522)⟩,⟨powerIntervalFromScaled (674333897944192653/1000000000000000000:ℚ) (5614123532340,5618888974260), powerIntervalFromScaled (1059181509884672417/1000000000000000000:ℚ) (10877541696898,10878888507287)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843)⟩,⟨powerIntervalFromScaled (421392327432457883/1000000000000000000:ℚ) (2819176475937,2824427499057), powerIntervalFromScaled (610881088553523361/1000000000000000000:ℚ) (4857375168537,4862532882763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934)⟩,⟨powerIntervalFromScaled (849409360828957883/1000000000000000000:ℚ) (7873144556460,7875912070612), powerIntervalFromScaled (1051917566062623361/1000000000000000000:ℚ) (10768579631534,10769753358261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30164781566331,30320085260522), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31366718813024,31533940894758)⟩,⟨powerIntervalFromScaled (835505537652757883/1000000000000000000:ℚ) (7685049988050,7688024603518), powerIntervalFromScaled (1044752249145023361/1000000000000000000:ℚ) (10661437745356,10662442864543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (225787961920987231/500000000000000000:ℚ) (3119898345406,3125243909933), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (444193083476737231/500000000000000000:ℚ) (8408056903208,8410199904709), powerIntervalFromScaled (548351960229322269/500000000000000000:ℚ) (11445882981197,11448158316766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31366718813024,31533940894758), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (440645940651087231/500000000000000000:ℚ) (8309867146956,8312128626042), powerIntervalFromScaled (548351960229322269/500000000000000000:ℚ) (11445882981197,11448158316766)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1511391296023,1524670852146)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480)⟩,⟨powerIntervalFromScaled (304945106613794543/1000000000000000000:ℚ) (1755192564563,1759686913384), powerIntervalFromScaled (578942573112480397/1000000000000000000:ℚ) (4489866085470,4495153315942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696), powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502)⟩,⟨powerIntervalFromScaled (366956478311594543/1000000000000000000:ℚ) (2302023236336,2306998039808), powerIntervalFromScaled (635621796445880397/1000000000000000000:ℚ) (5148293893542,5153319939980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1511391296023,1524670852146), powerIntervalFromScaled (772306339/1511616000:ℚ) (2344401215006,2360198100979)⟩,⟨powerIntervalFromScaled (284134989963894543/1000000000000000000:ℚ) (1582523503714,1586817213325), powerIntervalFromScaled (567958204686480397/1000000000000000000:ℚ) (4365609898517,4370931093269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (41145532844041787/100000000000000000:ℚ) (2722311990217,2727522746622), powerIntervalFromScaled (330842380792063229/500000000000000000:ℚ) (5460508097171,5465365993946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (47304878371141787/100000000000000000:ℚ) (3339637938875,3345025373008), powerIntervalFromScaled (361747458815063229/500000000000000000:ℚ) (6223814503260,6228153678268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2344401215006,2360198100979), powerIntervalFromScaled (51813019/85658240:ℚ) (3376032842976,3393047702570)⟩,⟨powerIntervalFromScaled (37786764361941787/100000000000000000:ℚ) (2402998622284,2408039702303), powerIntervalFromScaled (320461086470463229/500000000000000000:ℚ) (5211314636380,5216308929293)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388)⟩,⟨powerIntervalFromScaled (516229151015581199/1000000000000000000:ℚ) (3795604116014,3801012079114), powerIntervalFromScaled (158637177117886877/250000000000000000:ℚ) (5135564685766,5140597008800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796)⟩,⟨powerIntervalFromScaled (575472591774781199/1000000000000000000:ℚ) (4450493792235,4455792338354), powerIntervalFromScaled (174014378672811877/250000000000000000:ℚ) (5881076291354,5885666473482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3376032842976,3393047702570), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3968066938413,3985083451560)⟩,⟨powerIntervalFromScaled (475098871298381199/1000000000000000000:ℚ) (3360864278753,3366254608648), powerIntervalFromScaled (150245502810686877/250000000000000000:ℚ) (4742489126681,4747691869362)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476)⟩,⟨powerIntervalFromScaled (138046021898324551/250000000000000000:ℚ) (4189120998414,4194481464764), powerIntervalFromScaled (122177122153427413/200000000000000000:ℚ) (4857427851341,4862585543995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644)⟩,⟨powerIntervalFromScaled (152425493194124551/250000000000000000:ℚ) (4843644918234,4848808225812), powerIntervalFromScaled (134019245111907413/200000000000000000:ℚ) (5562509169887,5567306373613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3968066938413,3985083451560), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4283414259834,4300260388728)⟩,⟨powerIntervalFromScaled (126747372267024551/250000000000000000:ℚ) (3696486866684,3701897571643), powerIntervalFromScaled (113950141065247413/200000000000000000:ℚ) (4385811156801,4391127179621)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040)⟩,⟨powerIntervalFromScaled (275862551859887971/500000000000000000:ℚ) (4184020359666,4189381800714), powerIntervalFromScaled (30450737535436061/50000000000000000:ℚ) (4835648232834,4840814771719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503)⟩,⟨powerIntervalFromScaled (303572579936737971/500000000000000000:ℚ) (4813914455132,4819089677969), powerIntervalFromScaled (33326149974176061/50000000000000000:ℚ) (5519105470940,5523928839650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4283414259834,4300260388728), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4611746997676,4628301603961)⟩,⟨powerIntervalFromScaled (251134610513837971/500000000000000000:ℚ) (3646173191697,3651583800277), powerIntervalFromScaled (28189963881786061/50000000000000000:ℚ) (4318853530159,4324186167557)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545)⟩,⟨powerIntervalFromScaled (547792624746206601/1000000000000000000:ℚ) (4140400109491,4145769511735), powerIntervalFromScaled (603686362810919341/1000000000000000000:ℚ) (4773788381378,4778979257743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156)⟩,⟨powerIntervalFromScaled (600738874385106601/1000000000000000000:ℚ) (4739678346395,4744882139891), powerIntervalFromScaled (659117771125419341/1000000000000000000:ℚ) (5429499222910,5434375018340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4611746997676,4628301603961), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4953136399445,4969273257491)⟩,⟨powerIntervalFromScaled (493877329251606601/1000000000000000000:ℚ) (3557266009038,3562673943628), powerIntervalFromScaled (554190934211819341/1000000000000000000:ℚ) (4211446024117,4216802117063)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495)⟩,⟨powerIntervalFromScaled (540409760774031053/1000000000000000000:ℚ) (4058900327497,4064282789222), powerIntervalFromScaled (23797088718211221/40000000000000000:ℚ) (4672650497321,4677878620470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156), powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921)⟩,⟨powerIntervalFromScaled (590502684831431053/1000000000000000000:ℚ) (4621824464112,4627070095355), powerIntervalFromScaled (25916133264683221/40000000000000000:ℚ) (5294690088738,5299640654123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4953136399445,4969273257491), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5307651727807,5323239644795)⟩,⟨powerIntervalFromScaled (481835797344031053/1000000000000000000:ℚ) (3430917332399,3436315827508), powerIntervalFromScaled (21638047606139221/40000000000000000:ℚ) (4064859696443,4070241284153)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467)⟩,⟨powerIntervalFromScaled (62081012069032743/125000000000000000:ℚ) (3586543583311,3591952755180), powerIntervalFromScaled (149780852202645163/250000000000000000:ℚ) (4721016220254,4726226928439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (67485297267032743/125000000000000000:ℚ) (4053098236555,4058481536874), powerIntervalFromScaled (162315491619020163/250000000000000000:ℚ) (5310964932931,5315906736795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5307651727807,5323239644795), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6056327984008,6070405133571)⟩,⟨powerIntervalFromScaled (53519336942732743/125000000000000000:ℚ) (2885706813451,2890982647984), powerIntervalFromScaled (135116230394570163/250000000000000000:ℚ) (4059507340780,4064889714067)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (295345436754012769/500000000000000000:ℚ) (4623982652428,4629227556869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (316996542456612769/500000000000000000:ℚ) (5128977687861,5134013240663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6056327984008,6070405133571), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (261028600799712769/500000000000000000:ℚ) (3858550423313,3863954663716)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (5005348887/4282912000:ℚ) (13981207686349,14003017742945)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (545223548589/2000000000000:ℚ) (1489385832577,1493559983893)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753), powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63974787785820163/250000000000000000:ℚ) (1357538106205,1361528209777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819)⟩,⟨powerIntervalFromScaled (25427577736606601/1000000000000000000:ℚ) (46087842887,46453695002), powerIntervalFromScaled (92773453610220163/250000000000000000:ℚ) (2340149391700,2345149970160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (13981207686349,14003017742945), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16510297907263,16548846328782)⟩,⟨powerIntervalFromScaled (133545423635606601/1000000000000000000:ℚ) (523533924466,525808528399), powerIntervalFromScaled (117683681809295163/250000000000000000:ℚ) (3315729857509,3321113792488)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557)⟩,⟨powerIntervalFromScaled (29813842980399551/250000000000000000:ℚ) (443540020477,445575647726), powerIntervalFromScaled (14663821778741061/50000000000000000:ℚ) (1657673934187,1662058207123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16928551334946,16970050813211)⟩,⟨powerIntervalFromScaled (58425663710449551/250000000000000000:ℚ) (1188553759628,1192280104247), powerIntervalFromScaled (21688289247011061/50000000000000000:ℚ) (2941283072694,2946577902403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16510297907263,16548846328782), powerIntervalFromScaled (263954041/201548800:ℚ) (17859463630955,17907703399581)⟩,⟨powerIntervalFromScaled (83166329666799551/250000000000000000:ℚ) (1993817695763,1998548606112), powerIntervalFromScaled (26376552178861061/50000000000000000:ℚ) (3917969536804,3923368877997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (171557877831181199/1000000000000000000:ℚ) (755653333896,758527199763), powerIntervalFromScaled (90266350715436877/250000000000000000:ℚ) (2248080536433,2253017281969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16928551334946,16970050813211), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (311082349948981199/1000000000000000000:ℚ) (1807188484348,1811738236569), powerIntervalFromScaled (132158257050236877/250000000000000000:ℚ) (3929966505157,3935364695840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (17859463630955,17907703399581), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707)⟩,⟨powerIntervalFromScaled (404173579549881199/1000000000000000000:ℚ) (2652016708228,2657195079237), powerIntervalFromScaled (153909025852761877/250000000000000000:ℚ) (4912870097976,4918004625689)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349)⟩,⟨powerIntervalFromScaled (256698962993720279/1000000000000000000:ℚ) (1363759081737,1367758279189), powerIntervalFromScaled (180176129388213229/500000000000000000:ℚ) (2241578105204,2246510135433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19163439538564,19221500660172)⟩,⟨powerIntervalFromScaled (423054429330920279/1000000000000000000:ℚ) (2835483070998,2840740386893), powerIntervalFromScaled (271066180229363229/500000000000000000:ℚ) (4077870151388,4083249786369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707), powerIntervalFromScaled (47286884907/34263296000:ℚ) (19989865367268,20054368220289)⟩,⟨powerIntervalFromScaled (509400129286220279/1000000000000000000:ℚ) (3722266353185,3727676716681), powerIntervalFromScaled (312709558235213229/500000000000000000:ℚ) (5027673148106,5032756798043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653)⟩,⟨powerIntervalFromScaled (140457889165579061/500000000000000000:ℚ) (1556323646005,1560584560150), powerIntervalFromScaled (97197137167071557/250000000000000000:ℚ) (2505431412331,2510533349122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19163439538564,19221500660172), powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247)⟩,⟨powerIntervalFromScaled (230674280192429061/500000000000000000:ℚ) (3219316439415,3224683672966), powerIntervalFromScaled (146308086481921557/250000000000000000:ℚ) (4561513204752,4566778545340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (19989865367268,20054368220289), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20728590220443,20798987008945)⟩,⟨powerIntervalFromScaled (271995571627629061/500000000000000000:ℚ) (4098371136938,4103747571231), powerIntervalFromScaled (166144465774371557/250000000000000000:ℚ) (5495523467214,5500360841872)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564)⟩,⟨powerIntervalFromScaled (151922582670712349/500000000000000000:ℚ) (1745924693093,1750408930612), powerIntervalFromScaled (415964051416295433/1000000000000000000:ℚ) (2766129131354,2771358719720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20735964455613,20806420709306)⟩,⟨powerIntervalFromScaled (249399310116162349/500000000000000000:ℚ) (3609319739669,3614729630988), powerIntervalFromScaled (627524468090495433/1000000000000000000:ℚ) (5052489176254,5057561319108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20728590220443,20798987008945), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21481671492018,21558203815591)⟩,⟨powerIntervalFromScaled (288758263372112349/500000000000000000:ℚ) (4473672065076,4478964011401), powerIntervalFromScaled (702702778718995433/1000000000000000000:ℚ) (5963520006894,5968052427541)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508)⟩,⟨powerIntervalFromScaled (32546980396111787/100000000000000000:ℚ) (1930952071054,1935624955296), powerIntervalFromScaled (441859082080719423/1000000000000000000:ℚ) (3022035073667,3027354759476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20735964455613,20806420709306), powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636)⟩,⟨powerIntervalFromScaled (53538885943771787/100000000000000000:ℚ) (4003769052773,4009158988006), powerIntervalFromScaled (668990715593519423/1000000000000000000:ℚ) (5549069097195,5553874456331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21481671492018,21558203815591), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22249144971566,22332057461420)⟩,⟨powerIntervalFromScaled (60995956307821787/100000000000000000:ℚ) (4846643383101,4851805474057), powerIntervalFromScaled (739774825171919423/1000000000000000000:ℚ) (6430068756797,6434243417498)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409)⟩,⟨powerIntervalFromScaled (92198213758410821/250000000000000000:ℚ) (2318921174076,2323907514993), powerIntervalFromScaled (432576041129680397/1000000000000000000:ℚ) (2929470898759,2934761821432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21958983888142,22039469376089)⟩,⟨powerIntervalFromScaled (148530995137085821/250000000000000000:ℚ) (4663410346458,4668641713242), powerIntervalFromScaled (667664271897680397/1000000000000000000:ℚ) (5532956684269,5537771757355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22249144971566,22332057461420), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22638289837166,22724485084423)⟩,⟨powerIntervalFromScaled (166081001850285821/250000000000000000:ℚ) (5492448194613,5497287384812), powerIntervalFromScaled (736165842731080397/1000000000000000000:ℚ) (6384161694599,6388373823850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327)⟩,⟨powerIntervalFromScaled (379083206748216649/1000000000000000000:ℚ) (2414332747966,2419380872816), powerIntervalFromScaled (111017650566069163/250000000000000000:ℚ) (3044221301786,3049547257533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21958983888142,22039469376089), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403)⟩,⟨powerIntervalFromScaled (612288267470216649/1000000000000000000:ℚ) (4873777246671,4878928204383), powerIntervalFromScaled (171807423442969163/250000000000000000:ℚ) (5772120189623,5776784100216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22638289837166,22724485084423), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23031045951304,23120586234445)⟩,⟨powerIntervalFromScaled (680218862372616649/1000000000000000000:ℚ) (5686052209808,5690772228082), powerIntervalFromScaled (188347900344019163/250000000000000000:ℚ) (6604213957563,6608242136736)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193)⟩,⟨powerIntervalFromScaled (194519840845779051/500000000000000000:ℚ) (2507802841724,2512906113484), powerIntervalFromScaled (455233384604207861/1000000000000000000:ℚ) (3156990111375,3162344297204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22795187927327,22882715645331)⟩,⟨powerIntervalFromScaled (315115430284529051/500000000000000000:ℚ) (5084446664287,5089503724953), powerIntervalFromScaled (706577801318007861/1000000000000000000:ℚ) (6011762905458,6016260748446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23031045951304,23120586234445), powerIntervalFromScaled (814542909/548212736:ℚ) (23427417650224,23520365616767)⟩,⟨powerIntervalFromScaled (347917904174479051/500000000000000000:ℚ) (5878332003113,5882924078876), powerIntervalFromScaled (770342798461607861/1000000000000000000:ℚ) (6823055802364,6826890362402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093)⟩,⟨powerIntervalFromScaled (99665095487180457/250000000000000000:ℚ) (2599184260893,2604336492106), powerIntervalFromScaled (233031148045461727/500000000000000000:ℚ) (3267622393221,3272998517419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22795187927327,22882715645331), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472)⟩,⟨powerIntervalFromScaled (161987511746105457/250000000000000000:ℚ) (5295249420492,5300199685981), powerIntervalFromScaled (362853350864411727/500000000000000000:ℚ) (6251710665795,6256028169789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23427417650224,23520365616767), powerIntervalFromScaled (76967072203/51394944000:ℚ) (23827409240898,23923827905280)⟩,⟨powerIntervalFromScaled (177793254818530457/250000000000000000:ℚ) (6069131690608,6073587675328), powerIntervalFromScaled (393508709804811727/500000000000000000:ℚ) (7040523794593,7044155738654)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644)⟩,⟨powerIntervalFromScaled (101985862858974561/250000000000000000:ℚ) (2688336762929,2693532204346), powerIntervalFromScaled (23827764563811021/50000000000000000:ℚ) (3375969776166,3381362046709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947)⟩,⟨powerIntervalFromScaled (166361038518299561/250000000000000000:ℚ) (5506022050149,5510853207752), powerIntervalFromScaled (37230727355326021/50000000000000000:ℚ) (6491794745116,6495918268086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (23827409240898,23923827905280), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24231025001454,24330977742942)⟩,⟨powerIntervalFromScaled (181557177601824561/250000000000000000:ℚ) (6258300283014,6262612641172), powerIntervalFromScaled (40170674825301021/50000000000000000:ℚ) (7256459268063,7259880262814)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355)⟩,⟨powerIntervalFromScaled (208443537045902347/500000000000000000:ℚ) (2775126698255,2780360026810), powerIntervalFromScaled (486710369274372187/1000000000000000000:ℚ) (3481890134390,3487293246771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068)⟩,⟨powerIntervalFromScaled (341355773815452347/500000000000000000:ℚ) (5716606445607,5721306763172), powerIntervalFromScaled (763299532445672187/1000000000000000000:ℚ) (6731851536797,6735768061303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24231025001454,24330977742942), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24638269181592,24741819742218)⟩,⟨powerIntervalFromScaled (370500568261252347/500000000000000000:ℚ) (6445691462541,6449853262318), powerIntervalFromScaled (819529104860672187/1000000000000000000:ℚ) (7470708115721,7473910482370)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977)⟩,⟨powerIntervalFromScaled (212744736092464107/500000000000000000:ℚ) (2859426694028,2864693000213), powerIntervalFromScaled (496525571846563229/1000000000000000000:ℚ) (3585247305221,3590656429762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987)⟩,⟨powerIntervalFromScaled (349875315113114107/500000000000000000:ℚ) (5926849537673,5931407858360), powerIntervalFromScaled (781759893747563229/1000000000000000000:ℚ) (6971722263644,6975419391735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24638269181592,24741819742218), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25049146002993,25156358485521)⟩,⟨powerIntervalFromScaled (377744295111564107/500000000000000000:ℚ) (6631163380130,6635168283856), powerIntervalFromScaled (835362362500963229/1000000000000000000:ℚ) (7683120599034,7686097304113)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856)⟩,⟨powerIntervalFromScaled (433748904724494543/1000000000000000000:ℚ) (2941115374770,2946410149499), powerIntervalFromScaled (31624936350456339/62500000000000000:ℚ) (3685910837961,3691321606671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329)⟩,⟨powerIntervalFromScaled (716559839640594543/1000000000000000000:ℚ) (6136603008893,6141008745595), powerIntervalFromScaled (49999619140912589/62500000000000000:ℚ) (7211252716518,7214718664313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25049146002993,25156358485521), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25463659659718,25574598525632)⟩,⟨powerIntervalFromScaled (769689400361094543/1000000000000000000:ℚ) (6814578470790,6818420725165), powerIntervalFromScaled (53181964224056339/62500000000000000:ℚ) (7893551173794,7896295819718)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266)⟩,⟨powerIntervalFromScaled (88332733193946679/200000000000000000:ℚ) (3020077115084,3025396236091), powerIntervalFromScaled (128782180085399853/250000000000000000:ℚ) (3783755769856,3789164262874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813)⟩,⟨powerIntervalFromScaled (146627529480826679/200000000000000000:ℚ) (6345723035022,6349966164496), powerIntervalFromScaled (204499970699074853/250000000000000000:ℚ) (7450293017608,7453516609619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25463659659718,25574598525632), powerIntervalFromScaled (106647259499/68526592000:ℚ) (25881814318596,25996544386123)⟩,⟨powerIntervalFromScaled (156720386110606679/200000000000000000:ℚ) (6995803285056,6999477711181), powerIntervalFromScaled (216543624231824853/250000000000000000:ℚ) (8101858330642,8104365146074)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741)⟩,⟨powerIntervalFromScaled (28077005251707539/62500000000000000:ℚ) (3096201820398,3101541538213), powerIntervalFromScaled (130978236855858821/250000000000000000:ℚ) (3878662425953,3884065157608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853)⟩,⟨powerIntervalFromScaled (46842659838695039/62500000000000000:ℚ) (6554070051182,6558141107928), powerIntervalFromScaled (208944043058658821/250000000000000000:ℚ) (7688697405406,7691668068621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (25881814318596,25996544386123), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26303614119609,26422200561758)⟩,⟨powerIntervalFromScaled (49826536111576289/62500000000000000:ℚ) (7174708334857,7178210318077), powerIntervalFromScaled (220287451106283821/250000000000000000:ℚ) (8307904448755,8310168278774)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405)⟩,⟨powerIntervalFromScaled (114113129882825863/250000000000000000:ℚ) (3169384732367,3174741655916), powerIntervalFromScaled (106469971666108707/200000000000000000:ℚ) (3970516240114,3975910144649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153)⟩,⟨powerIntervalFromScaled (191398276166350863/250000000000000000:ℚ) (6761508539771,6765398609683), powerIntervalFromScaled (170664231601068707/200000000000000000:ℚ) (7926324038927,7929031796673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26303614119609,26422200561758), powerIntervalFromScaled (324771174371/205579776000:ℚ) (26729063176265,26851571518896)⟩,⟨powerIntervalFromScaled (202638942775050863/250000000000000000:ℚ) (7351167952301,7354493431890), powerIntervalFromScaled (179167123915928707/200000000000000000:ℚ) (8511555661416,8513571957522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285)⟩,⟨powerIntervalFromScaled (231661682199099/500000000000000:ℚ) (3239526256080,3244897337947), powerIntervalFromScaled (540437683243210457/1000000000000000000:ℚ) (4059207594791,4064590011765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279)⟩,⟨powerIntervalFromScaled (390733926990499/500000000000000:ℚ) (6967906837566,6971607551385), powerIntervalFromScaled (870633256742610457/1000000000000000000:ℚ) (8163034818939,8165470284564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (26729063176265,26851571518896), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27158165575961,27284661695880)⟩,⟨powerIntervalFromScaled (411796985179849/500000000000000:ℚ) (7525060160095,7528205618784), powerIntervalFromScaled (910230246102710457/1000000000000000000:ℚ) (8712681732266,8714446542227)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624)⟩,⟨powerIntervalFromScaled (469843040652878061/1000000000000000000:ℚ) (3306531806684,3311914328049), powerIntervalFromScaled (274087342862469913/500000000000000000:ℚ) (4144631677605,4150000337004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226)⟩,⟨powerIntervalFromScaled (797105398911478061/1000000000000000000:ℚ) (7173136959842,7176640486435), powerIntervalFromScaled (443855458492569913/500000000000000000:ℚ) (8398695224414,8400849594793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27158165575961,27284661695880), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27590925380344,27721475503418)⟩,⟨powerIntervalFromScaled (836337665076178061/1000000000000000000:ℚ) (7696266552434,7699229005800), powerIntervalFromScaled (462166010302169913/500000000000000000:ℚ) (8911155941256,8912665898801)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185)⟩,⟨powerIntervalFromScaled (476009999318846507/1000000000000000000:ℚ) (3370311673354,3375703228645), powerIntervalFromScaled (138889790369020571/250000000000000000:ℚ) (4226688352992,4232041360059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968)⟩,⟨powerIntervalFromScaled (812504360624346507/1000000000000000000:ℚ) (7377074439643,7380373479114), powerIntervalFromScaled (226138154488595571/250000000000000000:ℚ) (8633174162522,8635039211410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27590925380344,27721475503418), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28027346625663,28162017324959)⟩,⟨powerIntervalFromScaled (848785373310346507/1000000000000000000:ℚ) (7864672185397,7867449171126), powerIntervalFromScaled (234534827838370571/250000000000000000:ℚ) (9106854979382,9108107293760)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550)⟩,⟨powerIntervalFromScaled (481822719368563649/1000000000000000000:ℚ) (3430780898886,3436179380150), powerIntervalFromScaled (22503577486257217/40000000000000000:ℚ) (4305282047433,4310617867246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998)⟩,⟨powerIntervalFromScaled (827663386882363649/1000000000000000000:ℚ) (7579598180545,7582685957221), powerIntervalFromScaled (36846274736049217/40000000000000000:ℚ) (8866343830797,8867911902036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28027346625663,28162017324959), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28467433323105,28606291517058)⟩,⟨powerIntervalFromScaled (860935640628263649/1000000000000000000:ℚ) (8030165475961,8032755042983), powerIntervalFromScaled (38066020684289217/40000000000000000:ℚ) (9299658851406,9300651296819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414)⟩,⟨powerIntervalFromScaled (97455941346077127/200000000000000000:ℚ) (3487859173427,3493262754450), powerIntervalFromScaled (569263869272043287/1000000000000000000:ℚ) (4380321647037,4385639088838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851)⟩,⟨powerIntervalFromScaled (168516230214557127/200000000000000000:ℚ) (7780590321544,7783460576814), powerIntervalFromScaled (937522205515743287/1000000000000000000:ℚ) (9098079590223,9099343590831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28467433323105,28606291517058), powerIntervalFromScaled (42105583007/25697472000:ℚ) (28911189459140,29054302409736)⟩,⟨powerIntervalFromScaled (174557407822697127/200000000000000000:ℚ) (8192638108836,8195038806349), powerIntervalFromScaled (964864066004243287/1000000000000000000:ℚ) (9489450785891,9490181690801)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869)⟩,⟨powerIntervalFromScaled (98475898669282979/200000000000000000:ℚ) (3541470741054,3546877861236), powerIntervalFromScaled (575580843119372417/1000000000000000000:ℚ) (4451720406318,4457018607606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623)⟩,⟨powerIntervalFromScaled (171451270257442979/200000000000000000:ℚ) (7979936112776,7982583097825), powerIntervalFromScaled (953647193894772417/1000000000000000000:ℚ) (9328259848163,9329213241297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (28911189459140,29054302409736), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29358618995845,29506054306831)⟩,⟨powerIntervalFromScaled (176867633286462979/200000000000000000:ℚ) (8351984950478,8354195816866), powerIntervalFromScaled (977778414515572417/1000000000000000000:ℚ) (9676117151881,9676585388201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687)⟩,⟨powerIntervalFromScaled (248560318139884473/500000000000000000:ℚ) (3591544318149,3596953666148), powerIntervalFromScaled (581538771786461819/1000000000000000000:ℚ) (4519395867283,4524674277694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473)⟩,⟨powerIntervalFromScaled (435843854725084473/500000000000000000:ℚ) (8177523801041,8179942269478), powerIntervalFromScaled (969530424565061819/1000000000000000000:ℚ) (9556765950200,9557402748016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29358618995845,29506054306831), powerIntervalFromScaled (11389135331/6852659200:ℚ) (29809725871226,29961551486340)⟩,⟨powerIntervalFromScaled (447793822473284473/500000000000000000:ℚ) (8508103969641,8510124521286), powerIntervalFromScaled (990392046451761819/1000000000000000000:ℚ) (9859547381711,9859752353893)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541)⟩,⟨powerIntervalFromScaled (466665046637892653/1000000000000000000:ℚ) (3273815779541,3279192967372), powerIntervalFromScaled (9791618312479593/15625000000000000:ℚ) (5042337004833,5047413876897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299)⟩,⟨powerIntervalFromScaled (851037300263592653/1000000000000000000:ℚ) (7895262002705,7898004727905), powerIntervalFromScaled (2021207805223621/1953125000000000:ℚ) (10514055035704,10514830817800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (29809725871226,29961551486340), powerIntervalFromScaled (86625863951/51394944000:ℚ) (30722987271589,30883798677422)⟩,⟨powerIntervalFromScaled (871697450642692653/1000000000000000000:ℚ) (8177657690456,8180076001650), powerIntervalFromScaled (32781359990212311/31250000000000000:ℚ) (10724965444098,10726070345305)⟩⟩])

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058)⟩,⟨powerIntervalFromScaled (472991476772957883/1000000000000000000:ℚ) (3339045203944,3344432554374), powerIntervalFromScaled (637405157175023361/1000000000000000000:ℚ) (5169470627467,5174486129567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314)⟩,⟨powerIntervalFromScaled (877319635148957883/1000000000000000000:ℚ) (8255048700789,8257375585255), powerIntervalFromScaled (1066274405000623361/1000000000000000000:ℚ) (10984272339776,10985790249419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (30722987271589,30883798677422), powerIntervalFromScaled (10333319167/6046464000:ℚ) (31651004694753,31821077702846)⟩,⟨powerIntervalFromScaled (891326108178557883/1000000000000000000:ℚ) (8448854868761,8450948146552), powerIntervalFromScaled (1073465929953823361/1000000000000000000:ℚ) (11092823213276,11094516708350)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (238927301663337231/500000000000000000:ℚ) (3389463939508,3394857859657), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (451300229845237231/500000000000000000:ℚ) (8605890311093,8607789510808), powerIntervalFromScaled (548351960229322269/500000000000000000:ℚ) (11445882981197,11448158316766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (31651004694753,31821077702846), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (454860234737537231/500000000000000000:ℚ) (8705533543260,8707307408995), powerIntervalFromScaled (548351960229322269/500000000000000000:ℚ) (11445882981197,11448158316766)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T10Pack4Fast.wy smallRowParametersB5T10Pack4Fast.wz smallRowParametersB5T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6250207273129/8000000000000:ℚ),(5465607273129/8000000000000:ℚ),(-749/12500:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (409375663/1284873600:ℚ) (845366605761,855091268697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (442417719125863229/500000000000000000:ℚ) (8358866623913,8361069190962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (442417719125863229/500000000000000000:ℚ) (8358866623913,8361069190962)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (845366605761,855091268697), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1186495191242,1198262003060)⟩,⟨powerIntervalFromScaled (753781016148381199/1000000000000000000:ℚ) (6609215881381,6613239752720), powerIntervalFromScaled (213512158741061877/250000000000000000:ℚ) (7936226353702,7938922926521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740)⟩,⟨powerIntervalFromScaled (689599892780381199/1000000000000000000:ℚ) (5801310474829,5805954926820), powerIntervalFromScaled (199257486326586877/250000000000000000:ℚ) (7172142159559,7175646662962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502)⟩,⟨powerIntervalFromScaled (730411933904181199/1000000000000000000:ℚ) (6311187039604,6315457730295), powerIntervalFromScaled (209195824825086877/250000000000000000:ℚ) (7702275561828,7705231489761)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1186495191242,1198262003060), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1380482283352,1393195862863)⟩,⟨powerIntervalFromScaled (199423985413649551/250000000000000000:ℚ) (7180924344242,7184420217276), powerIntervalFromScaled (169581576008667413/200000000000000000:ℚ) (7852762667586,7855552944745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727)⟩,⟨powerIntervalFromScaled (182581382042049551/250000000000000000:ℚ) (6310093219477,6314364778558), powerIntervalFromScaled (156798629852247413/200000000000000000:ℚ) (7000921095747,7004590681449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502), powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259)⟩,⟨powerIntervalFromScaled (192744444253749551/250000000000000000:ℚ) (6831297359585,6835124424457), powerIntervalFromScaled (164930146565367413/200000000000000000:ℚ) (7539210792049,7542341339937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1380482283352,1393195862863), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1590324258667,1603919284969)⟩,⟨powerIntervalFromScaled (402353726463437971/500000000000000000:ℚ) (7273588582090,7276992435420), powerIntervalFromScaled (42704623764196061/50000000000000000:ℚ) (7936823227390,7939519125443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727), powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927)⟩,⟨powerIntervalFromScaled (367155560565537971/500000000000000000:ℚ) (6360609879115,6364841043021), powerIntervalFromScaled (39348038047001061/50000000000000000:ℚ) (7039781199935,7043413852833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160)⟩,⟨powerIntervalFromScaled (387201241253887971/500000000000000000:ℚ) (6875801939672,6879588278640), powerIntervalFromScaled (41374190894016061/50000000000000000:ℚ) (7577188974257,7580279311219)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1590324258667,1603919284969), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1816188280943,1830588289637)⟩,⟨powerIntervalFromScaled (807745826037006601/1000000000000000000:ℚ) (7313860733288,7317224052929), powerIntervalFromScaled (856333208112719341/1000000000000000000:ℚ) (7967349146631,7970010447438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369)⟩,⟨powerIntervalFromScaled (734491612163806601/1000000000000000000:ℚ) (6362900594860,6367129913017), powerIntervalFromScaled (786145946154019341/1000000000000000000:ℚ) (7029104612213,7032747443638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102)⟩,⟨powerIntervalFromScaled (773614282590506601/1000000000000000000:ℚ) (6865551033192,6869346790303), powerIntervalFromScaled (826132844327019341/1000000000000000000:ℚ) (7559071294556,7562180849286)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1816188280943,1830588289637), powerIntervalFromScaled (96107799229/205579776000:ℚ) (1935178395699,1949948873126)⟩,⟨powerIntervalFromScaled (819164874510931053/1000000000000000000:ℚ) (7465844035622,7469051466846), powerIntervalFromScaled (211121246078128721/250000000000000000:ℚ) (7806361238140,7809203047598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2679749505861,2696136721442)⟩,⟨powerIntervalFromScaled (744546089679331053/1000000000000000000:ℚ) (6490920332038,6495044585464), powerIntervalFromScaled (192852146882878721/250000000000000000:ℚ) (6836890763057,6840712732769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2295609273266,2311302431276)⟩,⟨powerIntervalFromScaled (783029518695931053/1000000000000000000:ℚ) (6988317299019,6991998795485), powerIntervalFromScaled (202612628192628721/250000000000000000:ℚ) (7349769367209,7353096270382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (96107799229/205579776000:ℚ) (1935178395699,1949948873126), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2058232824255,2073350692666)⟩,⟨powerIntervalFromScaled (408815187832255499/500000000000000000:ℚ) (7445362762383,7448591468025), powerIntervalFromScaled (33709879621123221/40000000000000000:ℚ) (7782834103459,7785701887028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2679749505861,2696136721442), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900)⟩,⟨powerIntervalFromScaled (370845307820555499/500000000000000000:ℚ) (6454480428882,6458634968957), powerIntervalFromScaled (30731595180475221/40000000000000000:ℚ) (6796432040113,6800290712779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2295609273266,2311302431276), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172)⟩,⟨powerIntervalFromScaled (389715270356955499/500000000000000000:ℚ) (6941308308803,6945033934532), powerIntervalFromScaled (32268156110855221/40000000000000000:ℚ) (7300042597240,7303419861537)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553)⟩ ![
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2058232824255,2073350692666), powerIntervalFromScaled (101672834347/205579776000:ℚ) (2185370171018,2200811088400)⟩,⟨powerIntervalFromScaled (101889262507370243/125000000000000000:ℚ) (7411816198823,7415079571322), powerIntervalFromScaled (420014947070755563/500000000000000000:ℚ) (7746098112242,7749006243665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2956251409953,2972977597680)⟩,⟨powerIntervalFromScaled (92237181141370243/125000000000000000:ℚ) (6406175082972,6410369305557), powerIntervalFromScaled (382117683350705563/500000000000000000:ℚ) (6743947329879,6747853087834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2587817355639,2604063205174)⟩,⟨powerIntervalFromScaled (96848611047695243/125000000000000000:ℚ) (6880829101008,6884610813009), powerIntervalFromScaled (400958403591855563/500000000000000000:ℚ) (7236662188078,7240102919936)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (101672834347/205579776000:ℚ) (2185370171018,2200811088400), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2316608605643,2332346990494)⟩,⟨powerIntervalFromScaled (811618555583204743/1000000000000000000:ℚ) (7365294079681,7368605158757), powerIntervalFromScaled (418168258534937381/500000000000000000:ℚ) (7696251074440,7699213544606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2956251409953,2972977597680), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356)⟩,⟨powerIntervalFromScaled (733169569397004743/1000000000000000000:ℚ) (6346127855132,6350370659903), powerIntervalFromScaled (379624196588187381/500000000000000000:ℚ) (6679569569685,6683532262917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2587817355639,2604063205174), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799)⟩,⟨powerIntervalFromScaled (769106843552704743/1000000000000000000:ℚ) (6807023071744,6810872170626), powerIntervalFromScaled (398045899303887381/500000000000000000:ℚ) (7159777044073,7163293672068)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2316608605643,2332346990494), powerIntervalFromScaled (404486717/755808000:ℚ) (2591459371651,2607711106190)⟩,⟨powerIntervalFromScaled (6345382840484687/8000000000000000:ℚ) (7121347660633,7124901770098), powerIntervalFromScaled (209892308448670163/250000000000000000:ℚ) (7739875313133,7742790253878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356), powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537)⟩,⟨powerIntervalFromScaled (5699157370607087/8000000000000000:ℚ) (6084412428260,6088857128989), powerIntervalFromScaled (190307959354020163/250000000000000000:ℚ) (6705150735319,6709090913336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611)⟩,⟨powerIntervalFromScaled (5968831120147887/8000000000000000:ℚ) (6510827513134,6514935093917), powerIntervalFromScaled (199282751831345163/250000000000000000:ℚ) (7173474597899,7176977792913)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2591459371651,2607711106190), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3191129915514,3208049336153)⟩,⟨powerIntervalFromScaled (187409252457903061/250000000000000000:ℚ) (6556049011798,6560118387004), powerIntervalFromScaled (104776757272896099/125000000000000000:ℚ) (7721578223428,7724513143261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028)⟩,⟨powerIntervalFromScaled (166188542111028061/250000000000000000:ℚ) (5497659596648,5502495708718), powerIntervalFromScaled (94689127582796099/125000000000000000:ℚ) (6657213348300,6661195600536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3760247559641,3777313481168)⟩,⟨powerIntervalFromScaled (173177648832528061/250000000000000000:ℚ) (5839691316236,5844309854962), powerIntervalFromScaled (98900279207833599/125000000000000000:ℚ) (7095440577389,7099019783173)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3191129915514,3208049336153), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3858278242259,3875327307192)⟩,⟨powerIntervalFromScaled (354657637077179441/500000000000000000:ℚ) (6045917931285,6050390949932), powerIntervalFromScaled (636755000548773/800000000000000:ℚ) (7157826337378,7161344875273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767)⟩,⟨powerIntervalFromScaled (310543419298429441/500000000000000000:ℚ) (4976730298678,4981837005765), powerIntervalFromScaled (568854180684373/800000000000000:ℚ) (6067815224583,6072272178799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3760247559641,3777313481168), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496)⟩,⟨powerIntervalFromScaled (320765038161979441/500000000000000000:ℚ) (5218558068944,5223548640204), powerIntervalFromScaled (591225589018613/800000000000000:ℚ) (6420611147845,6424793567161)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3858278242259,3875327307192), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5398769385929,5414198230173)⟩,⟨powerIntervalFromScaled (573371467619583307/1000000000000000000:ℚ) (4426706872431,4432012007228), powerIntervalFromScaled (370931087887162769/500000000000000000:ℚ) (6456667940324,6460820670778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (326784891886762769/500000000000000000:ℚ) (5362672208505,5367585690843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (337017596202312769/500000000000000000:ℚ) (5610480377759,5615248084496)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5398769385929,5414198230173), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9327650649494,9330656792863)⟩,⟨powerIntervalFromScaled (1946243207137/10000000000000:ℚ) (909056997866,912266438108), powerIntervalFromScaled (161265279490046939/250000000000000000:ℚ) (5260695052063,5265663681267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016)⟩,⟨powerIntervalFromScaled (64545727499/625000000000:ℚ) (359233648913,360994185063), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (396027004859/10000000000000:ℚ) (88207147649,88822567013), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9327650649494,9330656792863), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14400460338168,14424906595150)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (449007718596218801/1000000000000000000:ℚ) (3093936466368,3099275611314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (357470351016718801/1000000000000000000:ℚ) (2215361940708,2220274677775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123427550420095163/250000000000000000:ℚ) (3555502477357,3560910326139)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14400460338168,14424906595150), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17379236114304,17423969627244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (181189628582963229/500000000000000000:ℚ) (2260075872354,2265021243908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212734611073013229/500000000000000000:ℚ) (2859227313245,2864493545787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271)⟩,⟨powerIntervalFromScaled (13563731058921787/100000000000000000:ℚ) (535592636960,537901629406), powerIntervalFromScaled (322250733484313229/500000000000000000:ℚ) (5254009396693,5258981540523)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17379236114304,17423969627244), powerIntervalFromScaled (69242860141/51394944000:ℚ) (18981362918432,19038027019960)⟩,⟨powerIntervalFromScaled (26588716420530457/250000000000000000:ℚ) (375047581889,376861757171), powerIntervalFromScaled (367520036284780397/1000000000000000000:ℚ) (2307204800449,2312183161081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531)⟩,⟨powerIntervalFromScaled (42246583897005457/250000000000000000:ℚ) (739116321196,741951422997), powerIntervalFromScaled (422551396241880397/1000000000000000000:ℚ) (2830544749901,2835800174672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22029039268575,22110109084834)⟩,⟨powerIntervalFromScaled (96587572314630457/250000000000000000:ℚ) (2482444191040,2487533015899), powerIntervalFromScaled (674728242772180397/1000000000000000000:ℚ) (5618934298739,5623696744661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (69242860141/51394944000:ℚ) (18981362918432,19038027019960), powerIntervalFromScaled (720253777/513949440:ℚ) (20659274515737,20729112950224)⟩,⟨powerIntervalFromScaled (162911091904994543/1000000000000000000:ℚ) (700512799960,703255268801), powerIntervalFromScaled (22161350861711021/50000000000000000:ℚ) (3035752281286,3041075871792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611)⟩,⟨powerIntervalFromScaled (217521022545294543/1000000000000000000:ℚ) (1069947026768,1073467364304), powerIntervalFromScaled (24461470008646021/50000000000000000:ℚ) (3508324688515,3513729762495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22029039268575,22110109084834), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898)⟩,⟨powerIntervalFromScaled (467678726919294543/1000000000000000000:ℚ) (3284239945182,3289618884356), powerIntervalFromScaled (38833533065081021/50000000000000000:ℚ) (6905327732324,6909086818831)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20659274515737,20729112950224), powerIntervalFromScaled (146833272959/102789888000:ℚ) (21526790596349,21603694490853)⟩,⟨powerIntervalFromScaled (17185662343707539/62500000000000000:ℚ) (1508304989746,1512504103918), powerIntervalFromScaled (106722376850074853/250000000000000000:ℚ) (2873222059407,2878493411432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045)⟩,⟨powerIntervalFromScaled (20037713144320039/62500000000000000:ℚ) (1888799574206,1893431870449), powerIntervalFromScaled (117002637854874853/250000000000000000:ℚ) (3287654542155,3293034044425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24967161171297,25073640425148)⟩,⟨powerIntervalFromScaled (37852205966138789/62500000000000000:ℚ) (4796385157122,4801567278975), powerIntervalFromScaled (193471025207449853/250000000000000000:ℚ) (6869059598305,6872852134408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (146833272959/102789888000:ℚ) (21526790596349,21603694490853), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22413420202343,22497714627267)⟩,⟨powerIntervalFromScaled (151683356184049/500000000000000:ℚ) (1741898214299,1746378036373), powerIntervalFromScaled (92089986083348707/200000000000000000:ℚ) (3210133311211,3215498734572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487)⟩,⟨powerIntervalFromScaled (172074946146199/500000000000000:ℚ) (2095469881675,2100288487521), powerIntervalFromScaled (99288708007748707/200000000000000000:ℚ) (3584379514129,3589788606602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24967161171297,25073640425148), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007)⟩,⟨powerIntervalFromScaled (323701884931449/500000000000000:ℚ) (5288709916184,5293663682531), powerIntervalFromScaled (164257086878148707/200000000000000000:ℚ) (7494176965092,7497354830239)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22413420202343,22497714627267), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23319217234614,23411231837033)⟩,⟨powerIntervalFromScaled (331034855510246507/1000000000000000000:ℚ) (1979516733171,1984234703049), powerIntervalFromScaled (246653826982919913/500000000000000000:ℚ) (3551255929976,3556663566859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059)⟩,⟨powerIntervalFromScaled (366726276742446507/1000000000000000000:ℚ) (2299907740639,2304881086886), powerIntervalFromScaled (261963308534219913/500000000000000000:ℚ) (3878810696475,3884213416437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257)⟩,⟨powerIntervalFromScaled (688727870565146507/1000000000000000000:ℚ) (5790565613812,5795217253605), powerIntervalFromScaled (434137434494119913/500000000000000000:ℚ) (8130658319135,8133131629461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23319217234614,23411231837033), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24244234748526,24344303691110)⟩,⟨powerIntervalFromScaled (71593086052877127/200000000000000000:ℚ) (2219858613651,2224774692209), powerIntervalFromScaled (21018069380497217/40000000000000000:ℚ) (3895364479313,3900765841504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059), powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514)⟩,⟨powerIntervalFromScaled (77664387478957127/200000000000000000:ℚ) (2501027130352,2506126579044), powerIntervalFromScaled (22017909798113217/40000000000000000:ℚ) (4169835598156,4175199701746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936)⟩,⟨powerIntervalFromScaled (145919754057977127/200000000000000000:ℚ) (6300895490653,6305174340839), powerIntervalFromScaled (36593691515801217/40000000000000000:ℚ) (8777437268337,8779119650571)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24244234748526,24344303691110), powerIntervalFromScaled (313144168831/205579776000:ℚ) (24713967541706,24818190360258)⟩,⟨powerIntervalFromScaled (83528539074182979/200000000000000000:ℚ) (2782499348390,2787735709694), powerIntervalFromScaled (508992019858272417/1000000000000000000:ℚ) (3717898015708,3723308455580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102)⟩,⟨powerIntervalFromScaled (88484024898362979/200000000000000000:ℚ) (3027658638339,3032979935981), powerIntervalFromScaled (531083103242672417/1000000000000000000:ℚ) (3956681401909,3962076837512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28644754251166,28785308738856)⟩,⟨powerIntervalFromScaled (160700297112142979/200000000000000000:ℚ) (7257623655324,7261043486744), powerIntervalFromScaled (905703857718072417/1000000000000000000:ℚ) (8649277023280,8651121857015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (313144168831/205579776000:ℚ) (24713967541706,24818190360258), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25188524982262,25296986884072)⟩,⟨powerIntervalFromScaled (215561249766334473/500000000000000000:ℚ) (2915060149131,2920346210398), powerIntervalFromScaled (523935586224961819/1000000000000000000:ℚ) (3878907983192,3884310695477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313)⟩,⟨powerIntervalFromScaled (226509259293084473/500000000000000000:ℚ) (3134511650425,3139860688512), powerIntervalFromScaled (543059265549061819/1000000000000000000:ℚ) (4088089142392,4093467200832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28644754251166,28785308738856), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581)⟩,⟨powerIntervalFromScaled (412100585239334473/500000000000000000:ℚ) (7533189872934,7536326769954), powerIntervalFromScaled (928041919975861819/1000000000000000000:ℚ) (8963605901022,8965047419856)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25188524982262,25296986884072), powerIntervalFromScaled (318709203949/205579776000:ℚ) (25667913476699,25780700217149)⟩,⟨powerIntervalFromScaled (44441403197451849/100000000000000000:ℚ) (3047671247375,3052998156694), powerIntervalFromScaled (8417088650929593/15625000000000000:ℚ) (4040030166673,4045415311032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859)⟩,⟨powerIntervalFromScaled (46336723092611849/100000000000000000:ℚ) (3239975634507,3245346799833), powerIntervalFromScaled (135446128205687/244140625000000:ℚ) (4218087968683,4223442726885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29745245529455,29896441627779)⟩,⟨powerIntervalFromScaled (84478414407491849/100000000000000000:ℚ) (7810413222507,7813250548031), powerIntervalFromScaled (1855991825629871/1953125000000000:ℚ) (9279868954768,9280888346091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (318709203949/205579776000:ℚ) (25667913476699,25780700217149), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26152139383734,26269337262821)⟩,⟨powerIntervalFromScaled (457516211189992653/1000000000000000000:ℚ) (3180211589368,3185570846033), powerIntervalFromScaled (276632542736263199/500000000000000000:ℚ) (4201141803689,4206499936865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706)⟩,⟨powerIntervalFromScaled (473465059504292653/1000000000000000000:ℚ) (3343944549036,3349332586685), powerIntervalFromScaled (283133001880513199/500000000000000000:ℚ) (4346566196155,4351892140719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29745245529455,29896441627779), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751)⟩,⟨powerIntervalFromScaled (865249416465592653/1000000000000000000:ℚ) (8089184060680,8091705573412), powerIntervalFromScaled (486190222282763199/500000000000000000:ℚ) (9597953518056,9598532391878)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26152139383734,26269337262821), powerIntervalFromScaled (324274239067/205579776000:ℚ) (26641209015069,26762904873977)⟩,⟨powerIntervalFromScaled (94085595106002583/200000000000000000:ℚ) (3312564693957,3317948146732), powerIntervalFromScaled (567648647066923361/1000000000000000000:ℚ) (4362124221979,4367446295258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706), powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649)⟩,⟨powerIntervalFromScaled (96662164667582583/200000000000000000:ℚ) (3446316309195,3451716315783), powerIntervalFromScaled (577493950534123361/1000000000000000000:ℚ) (4473415841603,4478707861852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30867956124048,31030205738358)⟩,⟨powerIntervalFromScaled (177119203393182583/200000000000000000:ℚ) (8369395643700,8371585496596), powerIntervalFromScaled (994378733505023361/1000000000000000000:ℚ) (9917749681996,9917870069460)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (26641209015069,26762904873977), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27135128636144,27261409853862)⟩,⟨powerIntervalFromScaled (483148282526557883/1000000000000000000:ℚ) (3444618342523,3450018187417), powerIntervalFromScaled (581843205177526617/1000000000000000000:ℚ) (4522862588773,4528139945102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881)⟩,⟨powerIntervalFromScaled (492903361769357883/1000000000000000000:ℚ) (3546992601677,3552400018316), powerIntervalFromScaled (588469901079426617/1000000000000000000:ℚ) (4598532462706,4603785843515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30867956124048,31030205738358), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934)⟩,⟨powerIntervalFromScaled (905822993424457883/1000000000000000000:ℚ) (8650943966905,8652786705483), powerIntervalFromScaled (1016261626184726617/1000000000000000000:ℚ) (10238794502135,10239150150375)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27135128636144,27261409853862), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27633904466862,27764858956858)⟩,⟨powerIntervalFromScaled (123919027062039691/250000000000000000:ℚ) (3576264303407,3581673081033), powerIntervalFromScaled (297923813574072269/500000000000000000:ℚ) (4683245685749,4688470056557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539)⟩,⟨powerIntervalFromScaled (125560383449839691/250000000000000000:ℚ) (3645878717845,3651289322871), powerIntervalFromScaled (299596298408122269/500000000000000000:ℚ) (4721815012376,4727025426810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167)⟩,⟨powerIntervalFromScaled (231482352896864691/250000000000000000:ℚ) (8933727617948,8935208178494), powerIntervalFromScaled (519014043589522269/500000000000000000:ℚ) (10561201291143,10562050106609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27633904466862,27764858956858), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (254005223342987231/500000000000000000:ℚ) (3707398086042,3712808678621), powerIntervalFromScaled (609660800243916579/1000000000000000000:ℚ) (4843165706379,4848329208145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (255662108726037231/500000000000000000:ℚ) (3742883403134,3748293304614), powerIntervalFromScaled (609660800243916579/1000000000000000000:ℚ) (4843165706379,4848329208145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (472957177247837231/500000000000000000:ℚ) (9217647642347,9218751350006), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (51813019/171316480:ℚ) (755408508684,764496452902)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (755408508684,764496452902), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1355141345861,1367738858718)⟩,⟨powerIntervalFromScaled (383380914189994543/1000000000000000000:ℚ) (2454540773760,2459613261595), powerIntervalFromScaled (643556483420380397/1000000000000000000:ℚ) (5242726642523,5247704689307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503), powerIntervalFromScaled (649651937/2141456000:ℚ) (760428906556,769553648853)⟩,⟨powerIntervalFromScaled (443199435176494543/1000000000000000000:ℚ) (3035475502643,3040799015263), powerIntervalFromScaled (687423437443080397/1000000000000000000:ℚ) (5774504493139,5779166822443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696), powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502)⟩,⟨powerIntervalFromScaled (366956478311594543/1000000000000000000:ℚ) (2302023236336,2306998039808), powerIntervalFromScaled (635621796445880397/1000000000000000000:ℚ) (5148293893542,5153319939980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1355141345861,1367738858718), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686)⟩,⟨powerIntervalFromScaled (50108361690781787/100000000000000000:ℚ) (3633570191331,3638980616504), powerIntervalFromScaled (369924079927713229/500000000000000000:ℚ) (6431002672326,6435176565774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (760428906556,769553648853), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (57432999843071787/100000000000000000:ℚ) (4437553422356,4442855576028), powerIntervalFromScaled (399659701892963229/500000000000000000:ℚ) (7202346474398,7205821229509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (47304878371141787/100000000000000000:ℚ) (3339637938875,3345025373008), powerIntervalFromScaled (361747458815063229/500000000000000000:ℚ) (6223814503260,6228153678268)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2614367355461,2630655563381)⟩,⟨powerIntervalFromScaled (610541660116281199/1000000000000000000:ℚ) (4853421418961,4858580749696), powerIntervalFromScaled (181007712443961877/250000000000000000:ℚ) (6230570319929,6234904263529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740)⟩,⟨powerIntervalFromScaled (689599892780381199/1000000000000000000:ℚ) (5801310474829,5805954926820), powerIntervalFromScaled (199257486326586877/250000000000000000:ℚ) (7172142159559,7175646662962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796)⟩,⟨powerIntervalFromScaled (575472591774781199/1000000000000000000:ℚ) (4450493792235,4455792338354), powerIntervalFromScaled (174014378672811877/250000000000000000:ℚ) (5881076291354,5885666473482)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2614367355461,2630655563381), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2867512665481,2884143694680)⟩,⟨powerIntervalFromScaled (162150289618224551/250000000000000000:ℚ) (5303047251325,5307993326817), powerIntervalFromScaled (141024132724287413/200000000000000000:ℚ) (5993607492489,5998118415175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727)⟩,⟨powerIntervalFromScaled (182581382042049551/250000000000000000:ℚ) (6310093219477,6314364778558), powerIntervalFromScaled (156798629852247413/200000000000000000:ℚ) (7000921095747,7004590681449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644)⟩,⟨powerIntervalFromScaled (152425493194124551/250000000000000000:ℚ) (4843644918234,4848808225812), powerIntervalFromScaled (134019245111907413/200000000000000000:ℚ) (5562509169887,5567306373613)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2867512665481,2884143694680), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3133262987144,3150142473797)⟩,⟨powerIntervalFromScaled (325042567022037971/500000000000000000:ℚ) (5320833221026,5325769676630), powerIntervalFromScaled (35269471853551061/50000000000000000:ℚ) (5996955001923,6001463519030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727), powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927)⟩,⟨powerIntervalFromScaled (367155560565537971/500000000000000000:ℚ) (6360609879115,6364841043021), powerIntervalFromScaled (39348038047001061/50000000000000000:ℚ) (7039781199935,7043413852833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503)⟩,⟨powerIntervalFromScaled (303572579936737971/500000000000000000:ℚ) (4813914455132,4819089677969), powerIntervalFromScaled (33326149974176061/50000000000000000:ℚ) (5519105470940,5523928839650)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3133262987144,3150142473797), powerIntervalFromScaled (4901722849/8223191040:ℚ) (3270891089432,3287857602883)⟩,⟨powerIntervalFromScaled (662018894712406601/1000000000000000000:ℚ) (5464548498889,5469404044422), powerIntervalFromScaled (690719682836562821/1000000000000000000:ℚ) (5815117545564,5819752718374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2417772680439,2433716710018)⟩,⟨powerIntervalFromScaled (747432983998906601/1000000000000000000:ℚ) (6527827339804,6531920612143), powerIntervalFromScaled (774826293725562821/1000000000000000000:ℚ) (6881315808477,6885097072229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3721186437611,3738255796660)⟩,⟨powerIntervalFromScaled (616979075334706601/1000000000000000000:ℚ) (4928579889020,4933707685271), powerIntervalFromScaled (647798118696962821/1000000000000000000:ℚ) (5293430423635,5298381664097)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (4901722849/8223191040:ℚ) (3270891089432,3287857602883), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3411701366550,3428729157950)⟩,⟨powerIntervalFromScaled (659901209719466599/1000000000000000000:ℚ) (5438957103288,5443827467031), powerIntervalFromScaled (688276525036219341/1000000000000000000:ℚ) (5785006720138,5789662067078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2417772680439,2433716710018), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369)⟩,⟨powerIntervalFromScaled (746461082677566599/1000000000000000000:ℚ) (6515394816407,6519498559371), powerIntervalFromScaled (773588365935519341/1000000000000000000:ℚ) (6865214057496,6869010123827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3721186437611,3738255796660), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156)⟩,⟨powerIntervalFromScaled (612708344898866599/1000000000000000000:ℚ) (4878677070418,4883825994001), powerIntervalFromScaled (643246990218319341/1000000000000000000:ℚ) (5239033082389,5244013053839)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3411701366550,3428729157950), powerIntervalFromScaled (42457489033/68526592000:ℚ) (3555703769692,3572766391857)⟩,⟨powerIntervalFromScaled (656883122637831053/1000000000000000000:ℚ) (5402550679200,5407441818398), powerIntervalFromScaled (171233418937953721/250000000000000000:ℚ) (5743888097099,5748570621308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2679749505861,2696136721442)⟩,⟨powerIntervalFromScaled (744546089679331053/1000000000000000000:ℚ) (6490920332038,6495044585464), powerIntervalFromScaled (192852146882878721/250000000000000000:ℚ) (6836890763057,6840712732769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4049776064566,4066759204177)⟩,⟨powerIntervalFromScaled (607483841405831053/1000000000000000000:ℚ) (4817849283300,4823022944604), powerIntervalFromScaled (159435578481478721/250000000000000000:ℚ) (5173477337081,5178490829804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (42457489033/68526592000:ℚ) (3555703769692,3572766391857), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3702908089797,3719978406693)⟩,⟨powerIntervalFromScaled (326483802130905499/500000000000000000:ℚ) (5355434613579,5360352104393), powerIntervalFromScaled (27227778125151221/40000000000000000:ℚ) (5691877777756,5696594058397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2679749505861,2696136721442), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900)⟩,⟨powerIntervalFromScaled (370845307820555499/500000000000000000:ℚ) (6454480428882,6458634968957), powerIntervalFromScaled (30731595180475221/40000000000000000:ℚ) (6796432040113,6800290712779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4049776064566,4066759204177), powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921)⟩,⟨powerIntervalFromScaled (300654183969505499/500000000000000000:ℚ) (4746262800254,4751464128292), powerIntervalFromScaled (25251488945655221/40000000000000000:ℚ) (5096937702618,5101988787887)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3702908089797,3719978406693), powerIntervalFromScaled (263954041/403097600:ℚ) (4006960876340,4023962464847)⟩,⟨powerIntervalFromScaled (79099870301782743/125000000000000000:ℚ) (5114830278256,5119872725853), powerIntervalFromScaled (342291362595987381/500000000000000000:ℚ) (5739576643404,5744261992270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356)⟩,⟨powerIntervalFromScaled (90438940457920243/125000000000000000:ℚ) (6224023799522,6228362812621), powerIntervalFromScaled (386627862153037381/500000000000000000:ℚ) (6860889422964,6864689455554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396)⟩,⟨powerIntervalFromScaled (72057317932420243/125000000000000000:ℚ) (4461669736713,4466965122673), powerIntervalFromScaled (316452703144387381/500000000000000000:ℚ) (5116090872226,5121132707798)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (4006960876340,4023962464847), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4323935052193,4340751326313)⟩,⟨powerIntervalFromScaled (4958950664386287/8000000000000000:ℚ) (4962437576288,4967550615099), powerIntervalFromScaled (167633501681245163/250000000000000000:ℚ) (5567834281392,5572628240651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356), powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537)⟩,⟨powerIntervalFromScaled (5699157370607087/8000000000000000:ℚ) (6084412428260,6088857128989), powerIntervalFromScaled (190307959354020163/250000000000000000:ℚ) (6705150735319,6709090913336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (4469049079335087/8000000000000000:ℚ) (4260974369540,4266320140509), powerIntervalFromScaled (153538283681220163/250000000000000000:ℚ) (4895541165382,4900683032730)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4323935052193,4340751326313), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4996937828342,5013013049582)⟩,⟨powerIntervalFromScaled (142285159622178061/250000000000000000:ℚ) (4378932456490,4384250255779), powerIntervalFromScaled (83120811266121099/125000000000000000:ℚ) (5500232452637,5505067042366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028)⟩,⟨powerIntervalFromScaled (166188542111028061/250000000000000000:ℚ) (5497659596648,5502495708718), powerIntervalFromScaled (94689127582796099/125000000000000000:ℚ) (6657213348300,6661195600536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5715045581075,5729867870137)⟩,⟨powerIntervalFromScaled (124363789108303061/250000000000000000:ℚ) (3595085773489,3600495240029), powerIntervalFromScaled (75457885032658599/125000000000000000:ℚ) (4773518638160,4778709618082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4996937828342,5013013049582), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5722476714838,5737283762023)⟩,⟨powerIntervalFromScaled (261559814335629441/500000000000000000:ℚ) (3870060619560,3875464015303), powerIntervalFromScaled (492290367522533/800000000000000:ℚ) (4909676868312,4914812755269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767)⟩,⟨powerIntervalFromScaled (310543419298429441/500000000000000000:ℚ) (4976730298678,4981837005765), powerIntervalFromScaled (568854180684373/800000000000000:ℚ) (6067815224583,6072272178799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5715045581075,5729867870137), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6554573579744,6567404623523)⟩,⟨powerIntervalFromScaled (220053771260629441/500000000000000000:ℚ) (3004500026869,3009814587853), powerIntervalFromScaled (434841747303893/800000000000000:ℚ) (4093526802549,4098904006783)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5722476714838,5737283762023), powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001)⟩,⟨powerIntervalFromScaled (380411658936783307/1000000000000000000:ℚ) (2426738816477,2431794562744), powerIntervalFromScaled (277721164258212769/500000000000000000:ℚ) (4225386127644,4230739401512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (326784891886762769/500000000000000000:ℚ) (5362672208505,5367585690843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6554573579744,6567404623523), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (236116321012912769/500000000000000000:ℚ) (3331199603721,3336585831652)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001), powerIntervalFromScaled (796751069/755808000:ℚ) (11201057231851,11206967899507)⟩,⟨powerIntervalFromScaled (69932100493/10000000000000:ℚ) (6953453590,7028160215), powerIntervalFromScaled (112903050065721939/250000000000000000:ℚ) (3120265555240,3125611208284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016)⟩,⟨powerIntervalFromScaled (64545727499/625000000000:ℚ) (359233648913,360994185063), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11201057231851,11206967899507), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15938211989400,15972804586675)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (103282638256620163/250000000000000000:ℚ) (2738566394494,2743784256909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (357470351016718801/1000000000000000000:ℚ) (2215361940708,2220274677775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (165319456754895163/250000000000000000:ℚ) (5455588648077,5460449401712)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15938211989400,15972804586675), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17262627820496,17306519264599)⟩,⟨powerIntervalFromScaled (69412902734229061/500000000000000000:ℚ) (554139531330,556500637004), powerIntervalFromScaled (175317110450713229/500000000000000000:ℚ) (2153568177542,2158433623755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (649651937/513949440:ℚ) (16549494467694,16588317358757)⟩,⟨powerIntervalFromScaled (30447643706229061/500000000000000000:ℚ) (165681405635,166682860904), powerIntervalFromScaled (139407015158613229/500000000000000000:ℚ) (1539293467421,1543532716782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247)⟩,⟨powerIntervalFromScaled (192602484789229061/500000000000000000:ℚ) (2471669684211,2476752255712), powerIntervalFromScaled (310267739083113229/500000000000000000:ℚ) (4970258726713,4975368308209)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17262627820496,17306519264599), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18643740293832,18697835638479)⟩,⟨powerIntervalFromScaled (18805519592601787/100000000000000000:ℚ) (864457474671,867573597661), powerIntervalFromScaled (416665961007795433/1000000000000000000:ℚ) (2772970457032,2778202893174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16549494467694,16588317358757), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045)⟩,⟨powerIntervalFromScaled (11674186064581787/100000000000000000:ℚ) (429910965827,431903853468), powerIntervalFromScaled (352369324864395433/1000000000000000000:ℚ) (2169199689367,2174077341905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247), powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636)⟩,⟨powerIntervalFromScaled (45593352940881787/100000000000000000:ℚ) (3164106412995,3169462179398), powerIntervalFromScaled (709304033723495433/1000000000000000000:ℚ) (6045777560610,6050250681862)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18643740293832,18697835638479), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19355653542630,19415198262007)⟩,⟨powerIntervalFromScaled (280763908039216649/1000000000000000000:ℚ) (1555091068909,1559350424285), powerIntervalFromScaled (405237160489480397/1000000000000000000:ℚ) (2662247671998,2667430925121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18758250983301,18813214381895)⟩,⟨powerIntervalFromScaled (216944959992316649/1000000000000000000:ℚ) (1065798106449,1069310899185), powerIntervalFromScaled (345038772478280397/1000000000000000000:ℚ) (2103404202706,2108229343657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403)⟩,⟨powerIntervalFromScaled (571104348959816649/1000000000000000000:ℚ) (4401086159151,4406398180451), powerIntervalFromScaled (709614050129080397/1000000000000000000:ℚ) (6049649429504,6054119718848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19355653542630,19415198262007), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20081854731114,20147084642191)⟩,⟨powerIntervalFromScaled (75999152128680457/250000000000000000:ℚ) (1747199796202,1751685429151), powerIntervalFromScaled (433014701004007861/1000000000000000000:ℚ) (2933824304230,2939116674984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18758250983301,18813214381895), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531)⟩,⟨powerIntervalFromScaled (61064088145455457/250000000000000000:ℚ) (1268010983227,1271865469703), powerIntervalFromScaled (377140298738007861/1000000000000000000:ℚ) (2396224831516,2401261663713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472)⟩,⟨powerIntervalFromScaled (151482725400555457/250000000000000000:ℚ) (4799815501431,4804996280598), powerIntervalFromScaled (749378309432107861/1000000000000000000:ℚ) (6552734454684,6556806645803)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20081854731114,20147084642191), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20450324812334,20518486721356)⟩,⟨powerIntervalFromScaled (87918314857224561/250000000000000000:ℚ) (2162924541355,2167797313732), powerIntervalFromScaled (21108219717371021/50000000000000000:ℚ) (2826747377913,2832001339869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19918274013945,19982212401768)⟩,⟨powerIntervalFromScaled (74058502200249561/250000000000000000:ℚ) (1682223570206,1686636330075), powerIntervalFromScaled (18426848119431021/50000000000000000:ℚ) (2316564153949,2321548896456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947)⟩,⟨powerIntervalFromScaled (166361038518299561/250000000000000000:ℚ) (5506022050149,5510853207752), powerIntervalFromScaled (37230727355326021/50000000000000000:ℚ) (6491794745116,6495918268086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20450324812334,20518486721356), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20822380623490,20893534644813)⟩,⟨powerIntervalFromScaled (181465558805252347/500000000000000000:ℚ) (2265120333589,2270069304690), powerIntervalFromScaled (434700595120172187/1000000000000000000:ℚ) (2950574759935,2955872613973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19918274013945,19982212401768), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566)⟩,⟨powerIntervalFromScaled (154863018885802347/500000000000000000:ℚ) (1795656105109,1800193761405), powerIntervalFromScaled (383376956195472187/1000000000000000000:ℚ) (2454503647089,2459576112878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068)⟩,⟨powerIntervalFromScaled (341355773815452347/500000000000000000:ℚ) (5716606445607,5721306763172), powerIntervalFromScaled (763299532445672187/1000000000000000000:ℚ) (6731851536797,6735768061303)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20822380623490,20893534644813), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21198026677889,21272233307668)⟩,⟨powerIntervalFromScaled (186949867206464107/500000000000000000:ℚ) (2366119228437,2371136839686), powerIntervalFromScaled (446949844715663229/1000000000000000000:ℚ) (3073183273892,3078517057006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20712338563103,20782604343085)⟩,⟨powerIntervalFromScaled (161492380996814107/500000000000000000:ℚ) (1909389838637,1914042131942), powerIntervalFromScaled (397986948257363229/1000000000000000000:ℚ) (2592753975808,2597902918363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987)⟩,⟨powerIntervalFromScaled (349875315113114107/500000000000000000:ℚ) (5926849537673,5931407858360), powerIntervalFromScaled (781759893747563229/1000000000000000000:ℚ) (6971722263644,6975419391735)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21198026677889,21272233307668), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21577267456912,21654587570811)⟩,⟨powerIntervalFromScaled (384577467850694543/1000000000000000000:ℚ) (2465772822235,2470851942062), powerIntervalFromScaled (28681895756425089/62500000000000000:ℚ) (3194419478095,3199781714288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20712338563103,20782604343085), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611)⟩,⟨powerIntervalFromScaled (336008656372094543/1000000000000000000:ℚ) (2023244447149,2028001511296), powerIntervalFromScaled (25772828311425089/62500000000000000:ℚ) (2731137014092,2736351646224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329)⟩,⟨powerIntervalFromScaled (716559839640594543/1000000000000000000:ℚ) (6136603008893,6141008745595), powerIntervalFromScaled (49999619140912589/62500000000000000:ℚ) (7211252716518,7214718664313)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21577267456912,21654587570811), powerIntervalFromScaled (296401322689/205579776000:ℚ) (21960107410504,22040602261431)⟩,⟨powerIntervalFromScaled (78992542054486679/200000000000000000:ℚ) (2563939459059,2569073376105), powerIntervalFromScaled (117645071114524853/250000000000000000:ℚ) (3314136146900,3319519839637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21523028736948,21599901634321)⟩,⟨powerIntervalFromScaled (69759245792946679/200000000000000000:ℚ) (2137048948458,2141901313748), powerIntervalFromScaled (106627555436774853/250000000000000000:ℚ) (2869482654776,2874752648704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813)⟩,⟨powerIntervalFromScaled (146627529480826679/200000000000000000:ℚ) (6345723035022,6349966164496), powerIntervalFromScaled (204499970699074853/250000000000000000:ℚ) (7450293017608,7453516609619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (21960107410504,22040602261431), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22346550957651,22430282173526)⟩,⟨powerIntervalFromScaled (25315867936001289/62500000000000000:ℚ) (2660483807139,2665666222694), powerIntervalFromScaled (120489491400483821/250000000000000000:ℚ) (3432191912907,3437590536972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21523028736948,21599901634321), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045)⟩,⟨powerIntervalFromScaled (22584126226276289/62500000000000000:ℚ) (2250640832354,2255579426920), powerIntervalFromScaled (110105060338458821/250000000000000000:ℚ) (3007628147550,3012943633766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853)⟩,⟨powerIntervalFromScaled (46842659838695039/62500000000000000:ℚ) (6554070051182,6558141107928), powerIntervalFromScaled (208944043058658821/250000000000000000:ℚ) (7688697405406,7691668068621)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22346550957651,22430282173526), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22736602486842,22823632068398)⟩,⟨powerIntervalFromScaled (103712363726100863/250000000000000000:ℚ) (2755276486795,2760501506568), powerIntervalFromScaled (98608334905968707/200000000000000000:ℚ) (3548450949724,3553858442548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22350389131302,22434152648995)⟩,⟨powerIntervalFromScaled (93414149674625863/250000000000000000:ℚ) (2363865318125,2368881467784), powerIntervalFromScaled (90818746517908707/200000000000000000:ℚ) (3145417524680,3150769089787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153)⟩,⟨powerIntervalFromScaled (191398276166350863/250000000000000000:ℚ) (6761508539771,6765398609683), powerIntervalFromScaled (170664231601068707/200000000000000000:ℚ) (7926324038927,7929031796673)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22736602486842,22823632068398), powerIntervalFromScaled (604876135063/411159552000:ℚ) (22932982607880,23021684738462)⟩,⟨powerIntervalFromScaled (439183615267104043/1000000000000000000:ℚ) (2995263448641,3000575249684), powerIntervalFromScaled (483932550360910457/1000000000000000000:ℚ) (3452813570405,3458214184364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22350389131302,22434152648995), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22559839114196,22645370022411)⟩,⟨powerIntervalFromScaled (400562279713104043/1000000000000000000:ℚ) (2617371819795,2622533226259), powerIntervalFromScaled (446301078755810457/1000000000000000000:ℚ) (3066649815160,3071981867703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26536293851209,26657021226739)⟩,⟨powerIntervalFromScaled (796303567830704043/1000000000000000000:ℚ) (7162567647674,7166081542085), powerIntervalFromScaled (847466199188610457/1000000000000000000:ℚ) (7846770253032,7849567207907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (22932982607880,23021684738462), powerIntervalFromScaled (607290833/411159552:ℚ) (23130266356524,23220656675138)⟩,⟨powerIntervalFromScaled (221992956760599/500000000000000:ℚ) (3043370746171,3048696465940), powerIntervalFromScaled (489123222958245897/1000000000000000000:ℚ) (3507209190677,3512614187812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22559839114196,22645370022411), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487)⟩,⟨powerIntervalFromScaled (203335782076399/500000000000000:ℚ) (2676065500599,2681255255726), powerIntervalFromScaled (452822627793145897/1000000000000000000:ℚ) (3132526029356,3137874601354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26536293851209,26657021226739), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279)⟩,⟨powerIntervalFromScaled (402158518927049/500000000000000:ℚ) (7268418941260,7271827974132), powerIntervalFromScaled (855926735672345897/1000000000000000000:ℚ) (7961808935511,7964476528215)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23130266356524,23220656675138), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23328454272959,23420548464609)⟩,⟨powerIntervalFromScaled (56089201792245373/125000000000000000:ℚ) (3090967776549,3096306167075), powerIntervalFromScaled (247119658361719913/500000000000000000:ℚ) (3561086655887,3566494771969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22981875710243,23070995487392)⟩,⟨powerIntervalFromScaled (51590052519007873/125000000000000000:ℚ) (2734584109469,2739800244083), powerIntervalFromScaled (229642009500869913/500000000000000000:ℚ) (3198231244678,3203594264413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853)⟩,⟨powerIntervalFromScaled (101533908764620373/125000000000000000:ℚ) (7373973979380,7377276190222), powerIntervalFromScaled (432164201123919913/500000000000000000:ℚ) (8076571760781,8079107870015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23328454272959,23420548464609), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23527546895548,23621360691100)⟩,⟨powerIntervalFromScaled (453366534775978061/1000000000000000000:ℚ) (3138040255431,3143390117232), powerIntervalFromScaled (6241007904802941/12500000000000000:ℚ) (3614430997235,3619841020938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22981875710243,23070995487392), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640)⟩,⟨powerIntervalFromScaled (418708678504378061/1000000000000000000:ℚ) (2792910774036,2798151369192), powerIntervalFromScaled (5821063349227941/12500000000000000:ℚ) (3263748190725,3269123640808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226)⟩,⟨powerIntervalFromScaled (820166091209178061/1000000000000000000:ℚ) (7479217107221,7482410602965), powerIntervalFromScaled (10908387624960441/12500000000000000:ℚ) (8191042445981,8193445021558)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23527546895548,23621360691100), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23727544760844,23823093936898)⟩,⟨powerIntervalFromScaled (457944493622380233/1000000000000000000:ℚ) (3184574199487,3189934380941), powerIntervalFromScaled (126061743136845571/250000000000000000:ℚ) (3667227539078,3672638311343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23408098984491,23500880131109)⟩,⟨powerIntervalFromScaled (424636171666180233/1000000000000000000:ℚ) (2851028970288,2856292157007), powerIntervalFromScaled (118006397992120571/250000000000000000:ℚ) (3329059928717,3334445845806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868)⟩,⟨powerIntervalFromScaled (828001329415980233/1000000000000000000:ℚ) (7584132881186,7587215835746), powerIntervalFromScaled (220238592961095571/250000000000000000:ℚ) (8305204917237,8307471979659)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23727544760844,23823093936898), powerIntervalFromScaled (51412468729/34263296000:ℚ) (23928448403603,24025748782363)⟩,⟨powerIntervalFromScaled (462447311360346507/1000000000000000000:ℚ) (3230555919852,3235925316548), powerIntervalFromScaled (509138141663990079/1000000000000000000:ℚ) (3719461892792,3724872306188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23408098984491,23500880131109), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059)⟩,⟨powerIntervalFromScaled (430502733725046507/1000000000000000000:ℚ) (2908922510922,2914206469909), powerIntervalFromScaled (478305410233590079/1000000000000000000:ℚ) (3394149841000,3399544315493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968)⟩,⟨powerIntervalFromScaled (835776814685446507/1000000000000000000:ℚ) (7688706064548,7691676718376), powerIntervalFromScaled (889178302524490079/1000000000000000000:ℚ) (8419043305481,8421172945516)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (23928448403603,24025748782363), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24130258356799,24229325805941)⟩,⟨powerIntervalFromScaled (18674992405552743/40000000000000000:ℚ) (3275972015941,3281349570035), powerIntervalFromScaled (20558157839821217/40000000000000000:ℚ) (3771119950948,3776528949017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23838514308006,23935029782157)⟩,⟨powerIntervalFromScaled (17452328014812743/40000000000000000:ℚ) (2966575534414,2971878495756), powerIntervalFromScaled (19380973744685217/40000000000000000:ℚ) (3459001621146,3464402796861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452)⟩,⟨powerIntervalFromScaled (33739695143956743/40000000000000000:ℚ) (7792921623310,7795778282959), powerIntervalFromScaled (35893704741865217/40000000000000000:ℚ) (8532541942440,8534532320683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24130258356799,24229325805941), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24332975151636,24433825584182)⟩,⟨powerIntervalFromScaled (471226813741863649/1000000000000000000:ℚ) (3320809369590,3326194069138), powerIntervalFromScaled (32418387098827691/62500000000000000:ℚ) (3822187881800,3827594458398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23838514308006,23935029782157), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497)⟩,⟨powerIntervalFromScaled (442052408862563649/1000000000000000000:ℚ) (3023972494719,3029292737569), powerIntervalFromScaled (30667638419546441/62500000000000000:ℚ) (3523599264620,3529005338465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998)⟩,⟨powerIntervalFromScaled (851147854339963649/1000000000000000000:ℚ) (7896764722217,7899505759885), powerIntervalFromScaled (56590446135177691/62500000000000000:ℚ) (8645685356772,8647534703217)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24332975151636,24433825584182), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24536599317560,24639248691750)⟩,⟨powerIntervalFromScaled (1188757868898849/2500000000000000:ℚ) (3365055139515,3370446017806), powerIntervalFromScaled (523358694205643287/1000000000000000000:ℚ) (3872652124046,3878055322671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24273127013139,24373450227615)⟩,⟨powerIntervalFromScaled (1119337995013349/2500000000000000:ℚ) (3081098151587,3086434003832), powerIntervalFromScaled (496778847792143287/1000000000000000000:ℚ) (3587927059965,3593336281586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053)⟩,⟨powerIntervalFromScaled (2146857691664349/2500000000000000:ℚ) (8000220720934,8002844574015), powerIntervalFromScaled (913491681335943287/1000000000000000000:ℚ) (8758458270370,8760164883965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24536599317560,24639248691750), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24741131382272,24845595701436)⟩,⟨powerIntervalFromScaled (95940727711797127/200000000000000000:ℚ) (3408696756053,3414092890928), powerIntervalFromScaled (527947259367457311/1000000000000000000:ℚ) (3922499381866,3927898294982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24273127013139,24373450227615), powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514)⟩,⟨powerIntervalFromScaled (90671281623377127/200000000000000000:ℚ) (3137937561429,3143287399340), powerIntervalFromScaled (502814068775257311/1000000000000000000:ℚ) (3651969580481,3657380251906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851)⟩,⟨powerIntervalFromScaled (173255576375737127/200000000000000000:ℚ) (8103275170379,8105780341009), powerIntervalFromScaled (921476069708957311/1000000000000000000:ℚ) (8870845594807,8872407843016)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24741131382272,24845595701436), powerIntervalFromScaled (629023114433/411159552000:ℚ) (24946571871741,25052867184174)⟩,⟨powerIntervalFromScaled (483828115256853433/1000000000000000000:ℚ) (3451721916191,3457122429358), powerIntervalFromScaled (532459702249872417/1000000000000000000:ℚ) (3971716620214,3977110388562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24711942394128,24816147213679)⟩,⟨powerIntervalFromScaled (458915881003153433/1000000000000000000:ℚ) (3194476068701,3199838316576), powerIntervalFromScaled (508787705200372417/1000000000000000000:ℚ) (3715711676359,3721122151625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424)⟩,⟨powerIntervalFromScaled (873752107798553433/1000000000000000000:ℚ) (8205913809200,8208298863794), powerIntervalFromScaled (929400126574872417/1000000000000000000:ℚ) (8982832427919,8984248746274)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (24946571871741,25052867184174), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25152921310216,25261063709053)⟩,⟨powerIntervalFromScaled (97575281538482979/200000000000000000:ℚ) (3494118578855,3499522635189), powerIntervalFromScaled (134223959422484033/250000000000000000:ℚ) (4020291060329,4025678872237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24711942394128,24816147213679), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102)⟩,⟨powerIntervalFromScaled (92882691986222979/200000000000000000:ℚ) (3250699297776,3256072427563), powerIntervalFromScaled (128674896548709033/250000000000000000:ℚ) (3779138467224,3784547151996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623)⟩,⟨powerIntervalFromScaled (176233118747262979/200000000000000000:ℚ) (8308122560390,8310386129186), powerIntervalFromScaled (234315919211734033/250000000000000000:ℚ) (9094404050513,9095672942165)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25152921310216,25261063709053), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25360180220239,25470185843329)⟩,⟨powerIntervalFromScaled (122962086850086089/250000000000000000:ℚ) (3535874960423,3541281767270), powerIntervalFromScaled (541255482150661819/1000000000000000000:ℚ) (4068210175500,4073591266181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25154965707684,25263126446295)⟩,⟨powerIntervalFromScaled (117462247400711089/250000000000000000:ℚ) (3306593145246,3311975676163), powerIntervalFromScaled (520549542447261819/1000000000000000000:ℚ) (3842235335090,3847640686265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29360839648424,29508296492130)⟩,⟨powerIntervalFromScaled (222129545116711089/250000000000000000:ℚ) (8409887528025,8412028304615), powerIntervalFromScaled (945066547030761819/1000000000000000000:ℚ) (9205545923214,9206665958480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25360180220239,25470185843329), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25568349122654,25680234152440)⟩,⟨powerIntervalFromScaled (247871883692984473/500000000000000000:ℚ) (3576979530505,3582388336966), powerIntervalFromScaled (545538453692532123/1000000000000000000:ℚ) (4115461687020,4120835337863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25154965707684,25263126446295), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313)⟩,⟨powerIntervalFromScaled (237611158065234473/500000000000000000:ℚ) (3362143772665,3367534270802), powerIntervalFromScaled (526337406179832123/1000000000000000000:ℚ) (3904987917669,3910388442980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29360839648424,29508296492130), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473)⟩,⟨powerIntervalFromScaled (447904855102234473/500000000000000000:ℚ) (8511194994148,8513211735012), powerIntervalFromScaled (952808565195832123/1000000000000000000:ℚ) (9316243683418,9317213499324)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25568349122654,25680234152440), powerIntervalFromScaled (12523174631/8061952000:ℚ) (25777428536623,25891209200017)⟩,⟨powerIntervalFromScaled (49956250209910403/100000000000000000:ℚ) (3617421007904,3622831104123), powerIntervalFromScaled (8589758936660843/15625000000000000:ℚ) (4162033560353,4167399098209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25602202173568,25714393591770)⟩,⟨powerIntervalFromScaled (48053328701150403/100000000000000000:ℚ) (3417337599656,3422734677571), powerIntervalFromScaled (16626969097549811/31250000000000000:ℚ) (3967382102033,3972776359631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29846474408549,29998659090045)⟩,⟨powerIntervalFromScaled (90304002657720403/100000000000000000:ℚ) (8612031415742,8613922939778), powerIntervalFromScaled (15007649389829593/15625000000000000:ℚ) (9426483142367,9427301442195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (25777428536623,25891209200017), powerIntervalFromScaled (320548302059/205579776000:ℚ) (25987418979635,26103111547895)⟩,⟨powerIntervalFromScaled (50330438741061849/100000000000000000:ℚ) (3657188356819,3662599073258), powerIntervalFromScaled (138468414521494749/250000000000000000:ℚ) (4207914001485,4213270797947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25602202173568,25714393591770), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859)⟩,⟨powerIntervalFromScaled (48578175110511849/100000000000000000:ℚ) (3472161297403,3477563613706), powerIntervalFromScaled (134431548120594749/250000000000000000:ℚ) (4029404018597,4034790616633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29846474408549,29998659090045), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114)⟩,⟨powerIntervalFromScaled (91020897460321849/100000000000000000:ℚ) (8712383421843,8714148609895), powerIntervalFromScaled (242027341351969749/250000000000000000:ℚ) (9536250282328,9536915835150)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (25987418979635,26103111547895), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26198320967520,26315941756130)⟩,⟨powerIntervalFromScaled (5069692605879617/10000000000000000:ℚ) (3696270783222,3701681489929), powerIntervalFromScaled (278962767401713199/500000000000000000:ℚ) (4253091453466,4258438924140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26053656975149,26169954277370)⟩,⟨powerIntervalFromScaled (4909675586086617/10000000000000000:ℚ) (3526601782467,3532008041395), powerIntervalFromScaled (271663393463713199/500000000000000000:ℚ) (4091040035399,4096417631599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30336372889758,30493364519843)⟩,⟨powerIntervalFromScaled (9173164006669617/10000000000000000:ℚ) (8812237810752,8813875605134), powerIntervalFromScaled (487833905587363199/500000000000000000:ℚ) (9645531253881,9646042894094)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26198320967520,26315941756130), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26410135014458,26529700383009)⟩,⟨powerIntervalFromScaled (510556960272092653/1000000000000000000:ℚ) (3734657731426,3740067837302), powerIntervalFromScaled (56190002628266927/100000000000000000:ℚ) (4297554593116,4302892196888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26053656975149,26169954277370), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706)⟩,⟨powerIntervalFromScaled (496090561034992653/1000000000000000000:ℚ) (3580646210926,3586055161916), powerIntervalFromScaled (54886463255236927/100000000000000000:ℚ) (4152276752671,4157644053896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30336372889758,30493364519843), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299)⟩,⟨powerIntervalFromScaled (924362152495892653/1000000000000000000:ℚ) (8911581547340,8913090951358), powerIntervalFromScaled (98316473231166927/100000000000000000:ℚ) (9754312373295,9754669000159)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26410135014458,26529700383009), powerIntervalFromScaled (648340697929/411159552000:ℚ) (26622861632991,26744387985060)⟩,⟨powerIntervalFromScaled (257033663227292851/500000000000000000:ℚ) (3772338880836,3777747832893), powerIntervalFromScaled (565796958175223361/1000000000000000000:ℚ) (4341292327896,4346619566195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26509335259953,26629814091903)⟩,⟨powerIntervalFromScaled (250575305595042851/500000000000000000:ℚ) (3634281972815,3639692410056), powerIntervalFromScaled (554339568859523361/1000000000000000000:ℚ) (4213100997677,4218456759483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30830539937841,30992418046472)⟩,⟨powerIntervalFromScaled (465673039569042851/500000000000000000:ℚ) (9010401760464,9011781837937), powerIntervalFromScaled (990599964316423361/1000000000000000000:ℚ) (9862580120014,9862780697180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (26622861632991,26744387985060), powerIntervalFromScaled (325377697933/205579776000:ℚ) (26836501334036,26960005117068)⟩,⟨powerIntervalFromScaled (103500040091142583/200000000000000000:ℚ) (3809304142863,3814711425475), powerIntervalFromScaled (22784646303039029/40000000000000000:ℚ) (4384293792934,4389610208986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26509335259953,26629814091903), powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649)⟩,⟨powerIntervalFromScaled (101229512630382583/200000000000000000:ℚ) (3687496686842,3692907448832), powerIntervalFromScaled (22390057469363029/40000000000000000:ℚ) (4273499819793,4278842845981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30830539937841,30992418046472), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288)⟩,⟨powerIntervalFromScaled (187653606188142583/200000000000000000:ℚ) (9108685740480,9109935615259), powerIntervalFromScaled (39918933763919029/40000000000000000:ℚ) (9970321134221,9970364689258)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (26836501334036,26960005117068), powerIntervalFromScaled (217723364601/137053184000:ℚ) (27051054626895,27176552332084)⟩,⟨powerIntervalFromScaled (4069183007053531/7812500000000000:ℚ) (3845543658000,3850948792153), powerIntervalFromScaled (573357452999726617/1000000000000000000:ℚ) (4426548348207,4431853526285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26969242140199,27093978586295)⟩,⟨powerIntervalFromScaled (15971289757779749/31250000000000000:ℚ) (3740278195367,3745688164461), powerIntervalFromScaled (565100078420826617/1000000000000000000:ℚ) (4333460485832,4338789627990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31328980367618,31495824901622)⟩,⟨powerIntervalFromScaled (14767622805128937/15625000000000000:ℚ) (9206420936831,9207539792313), powerIntervalFromScaled (1005284709953526617/1000000000000000000:ℚ) (10077407838412,10077522214494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (217723364601/137053184000:ℚ) (27051054626895,27176552332084), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27266522019266,27394030181438)⟩,⟨powerIntervalFromScaled (524132843709157883/1000000000000000000:ℚ) (3881047793054,3886450335583), powerIntervalFromScaled (577020674358131389/1000000000000000000:ℚ) (4468045575854,4473339140521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26969242140199,27093978586295), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881)⟩,⟨powerIntervalFromScaled (515951595039557883/1000000000000000000:ℚ) (3792614559632,3798022661573), powerIntervalFromScaled (570385337502431389/1000000000000000000:ℚ) (4392970475588,4398284632632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31328980367618,31495824901622), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314)⟩,⟨powerIntervalFromScaled (951925417781457883/1000000000000000000:ℚ) (9303594955732,9304582034375), powerIntervalFromScaled (1012533901545731389/1000000000000000000:ℚ) (10183897162325,10184170315535)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27266522019266,27394030181438), powerIntervalFromScaled (657999489677/411159552000:ℚ) (27482904017255,27612439214751)⟩,⟨powerIntervalFromScaled (527332302053349687/1000000000000000000:ℚ) (3915807138519,3921206681348), powerIntervalFromScaled (290302826468722269/500000000000000000:ℚ) (4508775277629,4514056892978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27433382693321,27562453274143)⟩,⟨powerIntervalFromScaled (520758389292349687/1000000000000000000:ℚ) (3844494055217,3849899258676), powerIntervalFromScaled (287803529438322269/500000000000000000:ℚ) (4452017477586,4457315595286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314), powerIntervalFromScaled (11742144531/6852659200:ℚ) (31831698963359,32003590284181)⟩,⟨powerIntervalFromScaled (958660559817449687/1000000000000000000:ℚ) (9400195557937,9401050160770), powerIntervalFromScaled (509860379940222269/500000000000000000:ℚ) (10289819832140,10290252546001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (657999489677/411159552000:ℚ) (27482904017255,27612439214751), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27700201125383,27831779979946)⟩,⟨powerIntervalFromScaled (132613411589814691/250000000000000000:ℚ) (3949812506088,3955208675461), powerIntervalFromScaled (146028055344097323/250000000000000000:ℚ) (4548727472484,4553996841374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27433382693321,27562453274143), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539)⟩,⟨powerIntervalFromScaled (131375378491464691/250000000000000000:ℚ) (3895905167717,3901306483814), powerIntervalFromScaled (145191272183922323/250000000000000000:ℚ) (4510589385037,4515870455550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (31831698963359,32003590284181), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032)⟩,⟨powerIntervalFromScaled (241333285242414691/250000000000000000:ℚ) (9496210656584,9496932142719), powerIntervalFromScaled (256711281821247323/250000000000000000:ℚ) (10395163170358,10395756166385)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27700201125383,27831779979946), powerIntervalFromScaled (662828885551/411159552000:ℚ) (27918413846604,28052053023258)⟩,⟨powerIntervalFromScaled (106699344855246087/200000000000000000:ℚ) (3983054926304,3988447382009), powerIntervalFromScaled (587540213644716579/1000000000000000000:ℚ) (4587892394271,4593149257552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539), powerIntervalFromScaled (649651937/403097600:ℚ) (27901761962478,28035243632261)⟩,⟨powerIntervalFromScaled (106036165838046087/200000000000000000:ℚ) (3946836588632,3952233070459), powerIntervalFromScaled (585859274545016579/1000000000000000000:ℚ) (4568674291976,4573937353362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32338700479208,32515719360682)⟩,⟨powerIntervalFromScaled (194388603553606087/200000000000000000:ℚ) (9591628315107,9592216101244), powerIntervalFromScaled (1033906847387116579/1000000000000000000:ℚ) (10499914648804,10500668586985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (662828885551/411159552000:ℚ) (27918413846604,28052053023258), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (268230692330087231/500000000000000000:ℚ) (4015525646331,4020914080924), powerIntervalFromScaled (147722366255816537/250000000000000000:ℚ) (4626260489575,4631504625315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27901761962478,28035243632261), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (267398098123787231/500000000000000000:ℚ) (3997277211438,4002667953573), powerIntervalFromScaled (147722366255816537/250000000000000000:ℚ) (4626260489575,4631504625315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32338700479208,32515719360682), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (489245023960287231/500000000000000000:ℚ) (9686436745236,9686890305173), powerIntervalFromScaled (260226441273641537/250000000000000000:ℚ) (10604061886661,10604977365939)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T11Pack4Fast.wy smallRowParametersB5T11Pack4Fast.wz smallRowParametersB5T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(6973878273129/8000000000000:ℚ),(4617854273129/8000000000000:ℚ),(-47267/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (409375663/1284873600:ℚ) (845366605761,855091268697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (442417719125863229/500000000000000000:ℚ) (8358866623913,8361069190962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (442417719125863229/500000000000000000:ℚ) (8358866623913,8361069190962)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465), powerIntervalFromScaled (7463809213/25697472000:ℚ) (692199811469,700810782878)⟩,⟨powerIntervalFromScaled (803526138166581199/1000000000000000000:ℚ) (7257949901766,7261369407187), powerIntervalFromScaled (223922622451461877/250000000000000000:ℚ) (8509535468396,8511554255418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (845366605761,855091268697), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1186495191242,1198262003060)⟩,⟨powerIntervalFromScaled (753781016148381199/1000000000000000000:ℚ) (6609215881381,6613239752720), powerIntervalFromScaled (213512158741061877/250000000000000000:ℚ) (7936226353702,7938922926521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502)⟩,⟨powerIntervalFromScaled (730411933904181199/1000000000000000000:ℚ) (6311187039604,6315457730295), powerIntervalFromScaled (209195824825086877/250000000000000000:ℚ) (7702275561828,7705231489761)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (692199811469,700810782878), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126)⟩,⟨powerIntervalFromScaled (208384591032074551/250000000000000000:ℚ) (7658554363260,7661557612380), powerIntervalFromScaled (46146036123611061/50000000000000000:ℚ) (8891228908765,8892764749225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1186495191242,1198262003060), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1590324258667,1603919284969)⟩,⟨powerIntervalFromScaled (194155899860999551/250000000000000000:ℚ) (6904714701327,6908474355552), powerIntervalFromScaled (43674559224746061/50000000000000000:ℚ) (8202323816926,8204713104765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160)⟩,⟨powerIntervalFromScaled (186579657256224551/250000000000000000:ℚ) (6513573187223,6517678461432), powerIntervalFromScaled (42511701863921061/50000000000000000:ℚ) (7884346281259,7887101252045)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647)⟩,⟨powerIntervalFromScaled (868004275436006601/1000000000000000000:ℚ) (8126946160400,8129423797767), powerIntervalFromScaled (912974489307519341/1000000000000000000:ℚ) (8751194036922,8752909909131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1590324258667,1603919284969), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1816188280943,1830588289637)⟩,⟨powerIntervalFromScaled (807745826037006601/1000000000000000000:ℚ) (7313860733288,7317224052929), powerIntervalFromScaled (856333208112719341/1000000000000000000:ℚ) (7967349146631,7970010447438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102)⟩,⟨powerIntervalFromScaled (773614282590506601/1000000000000000000:ℚ) (6865551033192,6869346790303), powerIntervalFromScaled (826132844327019341/1000000000000000000:ℚ) (7559071294556,7562180849286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029)⟩,⟨powerIntervalFromScaled (870257347820631053/1000000000000000000:ℚ) (8157871517139,8160313030772), powerIntervalFromScaled (36586258836491221/40000000000000000:ℚ) (8774825356671,8776511077230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1816188280943,1830588289637), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2058232824255,2073350692666)⟩,⟨powerIntervalFromScaled (806824692556931053/1000000000000000000:ℚ) (7301644103581,7305019753674), powerIntervalFromScaled (34185840080147221/40000000000000000:ℚ) (7944360564492,7947047935932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172)⟩,⟨powerIntervalFromScaled (768624857606331053/1000000000000000000:ℚ) (6800774025906,6804628776555), powerIntervalFromScaled (32824461218467221/40000000000000000:ℚ) (7485169200838,7488356482878)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468)⟩,⟨powerIntervalFromScaled (108549017169020243/125000000000000000:ℚ) (8132267241467,8134738675596), powerIntervalFromScaled (456131416202737381/500000000000000000:ℚ) (8741201570796,8742930164419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2058232824255,2073350692666), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2316608605643,2332346990494)⟩,⟨powerIntervalFromScaled (100245063731195243/125000000000000000:ℚ) (7237240010662,7240680167573), powerIntervalFromScaled (424525125873087381/500000000000000000:ℚ) (7868268295256,7871041262397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799)⟩,⟨powerIntervalFromScaled (94931099727382743/125000000000000000:ℚ) (6682152847564,6686113273650), powerIntervalFromScaled (405468582394187381/500000000000000000:ℚ) (7356236301800,7359556619173)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298)⟩,⟨powerIntervalFromScaled (6899383789198287/8000000000000000:ℚ) (8050498806299,8053064998636), powerIntervalFromScaled (226452678664245163/250000000000000000:ℚ) (8650772158004,8652615112548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2316608605643,2332346990494), powerIntervalFromScaled (404486717/755808000:ℚ) (2591459371651,2607711106190)⟩,⟨powerIntervalFromScaled (6345382840484687/8000000000000000:ℚ) (7121347660633,7124901770098), powerIntervalFromScaled (209892308448670163/250000000000000000:ℚ) (7739875313133,7742790253878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611)⟩,⟨powerIntervalFromScaled (5968831120147887/8000000000000000:ℚ) (6510827513134,6514935093917), powerIntervalFromScaled (199282751831345163/250000000000000000:ℚ) (7173474597899,7176977792913)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557)⟩,⟨powerIntervalFromScaled (205990943022803061/250000000000000000:ℚ) (7530011049164,7533151295442), powerIntervalFromScaled (113413203486933599/125000000000000000:ℚ) (8671697477863,8673514092213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2591459371651,2607711106190), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3191129915514,3208049336153)⟩,⟨powerIntervalFromScaled (187409252457903061/250000000000000000:ℚ) (6556049011798,6560118387004), powerIntervalFromScaled (104776757272896099/125000000000000000:ℚ) (7721578223428,7724513143261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3760247559641,3777313481168)⟩,⟨powerIntervalFromScaled (173177648832528061/250000000000000000:ℚ) (5839691316236,5844309854962), powerIntervalFromScaled (98900279207833599/125000000000000000:ℚ) (7095440577389,7099019783173)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307)⟩,⟨powerIntervalFromScaled (393971743371429441/500000000000000000:ℚ) (7052664781548,7056285120228), powerIntervalFromScaled (696143103721813/800000000000000:ℚ) (8156793847459,8159236622809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3191129915514,3208049336153), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3858278242259,3875327307192)⟩,⟨powerIntervalFromScaled (354657637077179441/500000000000000000:ℚ) (6045917931285,6050390949932), powerIntervalFromScaled (636755000548773/800000000000000:ℚ) (7157826337378,7161344875273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3760247559641,3777313481168), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496)⟩,⟨powerIntervalFromScaled (320765038161979441/500000000000000000:ℚ) (5218558068944,5223548640204), powerIntervalFromScaled (591225589018613/800000000000000:ℚ) (6420611147845,6424793567161)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (410234340265312769/500000000000000000:ℚ) (7483260233256,7486449508925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3858278242259,3875327307192), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5398769385929,5414198230173)⟩,⟨powerIntervalFromScaled (573371467619583307/1000000000000000000:ℚ) (4426706872431,4432012007228), powerIntervalFromScaled (370931087887162769/500000000000000000:ℚ) (6456667940324,6460820670778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (337017596202312769/500000000000000000:ℚ) (5610480377759,5615248084496)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202)⟩,⟨powerIntervalFromScaled (1406620850899/5000000000000:ℚ) (1559639685616,1563904786238), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5398769385929,5414198230173), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9327650649494,9330656792863)⟩,⟨powerIntervalFromScaled (1946243207137/10000000000000:ℚ) (909056997866,912266438108), powerIntervalFromScaled (161265279490046939/250000000000000000:ℚ) (5260695052063,5265663681267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (396027004859/10000000000000:ℚ) (88207147649,88822567013), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (536063335624618801/1000000000000000000:ℚ) (4011161114641,4016550112244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9327650649494,9330656792863), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14400460338168,14424906595150)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (449007718596218801/1000000000000000000:ℚ) (3093936466368,3099275611314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123427550420095163/250000000000000000:ℚ) (3555502477357,3560910326139)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150246394092013229/500000000000000000:ℚ) (1717774578452,1722227658585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14400460338168,14424906595150), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17379236114304,17423969627244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (181189628582963229/500000000000000000:ℚ) (2260075872354,2265021243908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271)⟩,⟨powerIntervalFromScaled (13563731058921787/100000000000000000:ℚ) (535592636960,537901629406), powerIntervalFromScaled (322250733484313229/500000000000000000:ℚ) (5254009396693,5258981540523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (491168060894380397/1000000000000000000:ℚ) (3528712044032,3534118430795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17379236114304,17423969627244), powerIntervalFromScaled (720253777/513949440:ℚ) (20659274515737,20729112950224)⟩,⟨powerIntervalFromScaled (2698411492194543/1000000000000000000:ℚ) (1722958321,1745044108), powerIntervalFromScaled (536628629311180397/1000000000000000000:ℚ) (4017359901503,4022748097402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898)⟩,⟨powerIntervalFromScaled (282693835068594543/1000000000000000000:ℚ) (1570777363922,1575056449968), powerIntervalFromScaled (870072273378580397/1000000000000000000:ℚ) (8155329805811,8157774294902)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295)⟩,⟨powerIntervalFromScaled (85757573573799/500000000000000:ℚ) (755377594568,758250818483), powerIntervalFromScaled (120151134061124853/250000000000000000:ℚ) (3418079988898,3423477146336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20659274515737,20729112950224), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22413420202343,22497714627267)⟩,⟨powerIntervalFromScaled (108307552153449/500000000000000:ℚ) (1063424723522,1066933189582), powerIntervalFromScaled (129072880260424853/250000000000000000:ℚ) (3796276006677,3801683938096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007)⟩,⟨powerIntervalFromScaled (273639901132899/500000000000000:ℚ) (4134722432228,4140092821196), powerIntervalFromScaled (219281756253924853/250000000000000000:ℚ) (8252393539908,8254723578779)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23017751294658,23107177832713)⟩,⟨powerIntervalFromScaled (295644874788346507/1000000000000000000:ℚ) (1677324270470,1681731387637), powerIntervalFromScaled (231451126766919913/500000000000000000:ℚ) (3235213310073,3240583586272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22413420202343,22497714627267), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23319217234614,23411231837033)⟩,⟨powerIntervalFromScaled (331034855510246507/1000000000000000000:ℚ) (1979516733171,1984234703049), powerIntervalFromScaled (246653826982919913/500000000000000000:ℚ) (3551255929976,3556663566859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257)⟩,⟨powerIntervalFromScaled (688727870565146507/1000000000000000000:ℚ) (5790565613812,5795217253605), powerIntervalFromScaled (434137434494119913/500000000000000000:ℚ) (8130658319135,8133131629461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23017751294658,23107177832713), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581)⟩,⟨powerIntervalFromScaled (65563767253757127/200000000000000000:ℚ) (1951404706368,1956096794525), powerIntervalFromScaled (20023712018381217/40000000000000000:ℚ) (3628356856786,3633767187318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23319217234614,23411231837033), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24244234748526,24344303691110)⟩,⟨powerIntervalFromScaled (71593086052877127/200000000000000000:ℚ) (2219858613651,2224774692209), powerIntervalFromScaled (21018069380497217/40000000000000000:ℚ) (3895364479313,3900765841504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936)⟩,⟨powerIntervalFromScaled (145919754057977127/200000000000000000:ℚ) (6300895490653,6305174340839), powerIntervalFromScaled (36593691515801217/40000000000000000:ℚ) (8777437268337,8779119650571)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24999752756643,25106523341222)⟩,⟨powerIntervalFromScaled (179753250314784473/500000000000000000:ℚ) (2233874257303,2238800665095), powerIntervalFromScaled (537825317954672417/1000000000000000000:ℚ) (4030492336077,4035878787120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24244234748526,24344303691110), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25188524982262,25296986884072)⟩,⟨powerIntervalFromScaled (192074610107334473/500000000000000000:ℚ) (2461750991492,2466827745283), powerIntervalFromScaled (556871672239672417/1000000000000000000:ℚ) (4241326406315,4246676373808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581)⟩,⟨powerIntervalFromScaled (385004005202234473/500000000000000000:ℚ) (6818711770043,6822550274818), powerIntervalFromScaled (960978005990572417/1000000000000000000:ℚ) (9433507331536,9434315912771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24999752756643,25106523341222), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302)⟩,⟨powerIntervalFromScaled (390700139184392653/1000000000000000000:ℚ) (2523500319470,2528612344928), powerIntervalFromScaled (17955966336712311/31250000000000000:ℚ) (4440507450756,4445808785774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25188524982262,25296986884072), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26152139383734,26269337262821)⟩,⟨powerIntervalFromScaled (409577361746292653/1000000000000000000:ℚ) (2704126978518,2709329615726), powerIntervalFromScaled (9180584034792093/15625000000000000:ℚ) (4588088768233,4593345567569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751)⟩,⟨powerIntervalFromScaled (809947473846692653/1000000000000000000:ℚ) (7343086571358,7346420271383), powerIntervalFromScaled (7864630760310109/7812500000000000:ℚ) (10097770280776,10097914889824)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843)⟩,⟨powerIntervalFromScaled (421392327432457883/1000000000000000000:ℚ) (2819176475937,2824427499057), powerIntervalFromScaled (610881088553523361/1000000000000000000:ℚ) (4857375168537,4862532882763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26152139383734,26269337262821), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27135128636144,27261409853862)⟩,⟨powerIntervalFromScaled (434241319393057883/1000000000000000000:ℚ) (2946008556737,2951304929917), powerIntervalFromScaled (617499145055423361/1000000000000000000:ℚ) (4934667825914,4939792993764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934)⟩,⟨powerIntervalFromScaled (849409360828957883/1000000000000000000:ℚ) (7873144556460,7875912070612), powerIntervalFromScaled (1051917566062623361/1000000000000000000:ℚ) (10768579631534,10769753358261)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843), powerIntervalFromScaled (3231915337/2015488000:ℚ) (27600788000625,27731430887974)⟩,⟨powerIntervalFromScaled (122279792118989691/250000000000000000:ℚ) (3507166596518,3512571590709), powerIntervalFromScaled (296252410129872269/500000000000000000:ℚ) (4644801775816,4650039593211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27135128636144,27261409853862), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27633904466862,27764858956858)⟩,⟨powerIntervalFromScaled (123919027062039691/250000000000000000:ℚ) (3576264303407,3581673081033), powerIntervalFromScaled (297923813574072269/500000000000000000:ℚ) (4683245685749,4688470056557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167)⟩,⟨powerIntervalFromScaled (231482352896864691/250000000000000000:ℚ) (8933727617948,8935208178494), powerIntervalFromScaled (519014043589522269/500000000000000000:ℚ) (10561201291143,10562050106609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (27600788000625,27731430887974), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (252349400031137231/500000000000000000:ℚ) (3672042910619,3677453695322), powerIntervalFromScaled (609660800243916579/1000000000000000000:ℚ) (4843165706379,4848329208145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27633904466862,27764858956858), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (254005223342987231/500000000000000000:ℚ) (3707398086042,3712808678621), powerIntervalFromScaled (609660800243916579/1000000000000000000:ℚ) (4843165706379,4848329208145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (472957177247837231/500000000000000000:ℚ) (9217647642347,9218751350006), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (51813019/171316480:ℚ) (755408508684,764496452902)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480)⟩,⟨powerIntervalFromScaled (304945106613794543/1000000000000000000:ℚ) (1755192564563,1759686913384), powerIntervalFromScaled (578942573112480397/1000000000000000000:ℚ) (4489866085470,4495153315942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (755408508684,764496452902), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1355141345861,1367738858718)⟩,⟨powerIntervalFromScaled (383380914189994543/1000000000000000000:ℚ) (2454540773760,2459613261595), powerIntervalFromScaled (643556483420380397/1000000000000000000:ℚ) (5242726642523,5247704689307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696), powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502)⟩,⟨powerIntervalFromScaled (366956478311594543/1000000000000000000:ℚ) (2302023236336,2306998039808), powerIntervalFromScaled (635621796445880397/1000000000000000000:ℚ) (5148293893542,5153319939980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (41145532844041787/100000000000000000:ℚ) (2722311990217,2727522746622), powerIntervalFromScaled (330842380792063229/500000000000000000:ℚ) (5460508097171,5465365993946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1355141345861,1367738858718), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686)⟩,⟨powerIntervalFromScaled (50108361690781787/100000000000000000:ℚ) (3633570191331,3638980616504), powerIntervalFromScaled (369924079927713229/500000000000000000:ℚ) (6431002672326,6435176565774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (47304878371141787/100000000000000000:ℚ) (3339637938875,3345025373008), powerIntervalFromScaled (361747458815063229/500000000000000000:ℚ) (6223814503260,6228153678268)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388)⟩,⟨powerIntervalFromScaled (516229151015581199/1000000000000000000:ℚ) (3795604116014,3801012079114), powerIntervalFromScaled (158637177117886877/250000000000000000:ℚ) (5135564685766,5140597008800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2614367355461,2630655563381)⟩,⟨powerIntervalFromScaled (610541660116281199/1000000000000000000:ℚ) (4853421418961,4858580749696), powerIntervalFromScaled (181007712443961877/250000000000000000:ℚ) (6230570319929,6234904263529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796)⟩,⟨powerIntervalFromScaled (575472591774781199/1000000000000000000:ℚ) (4450493792235,4455792338354), powerIntervalFromScaled (174014378672811877/250000000000000000:ℚ) (5881076291354,5885666473482)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476)⟩,⟨powerIntervalFromScaled (138046021898324551/250000000000000000:ℚ) (4189120998414,4194481464764), powerIntervalFromScaled (122177122153427413/200000000000000000:ℚ) (4857427851341,4862585543995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2614367355461,2630655563381), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2867512665481,2884143694680)⟩,⟨powerIntervalFromScaled (162150289618224551/250000000000000000:ℚ) (5303047251325,5307993326817), powerIntervalFromScaled (141024132724287413/200000000000000000:ℚ) (5993607492489,5998118415175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644)⟩,⟨powerIntervalFromScaled (152425493194124551/250000000000000000:ℚ) (4843644918234,4848808225812), powerIntervalFromScaled (134019245111907413/200000000000000000:ℚ) (5562509169887,5567306373613)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040)⟩,⟨powerIntervalFromScaled (275862551859887971/500000000000000000:ℚ) (4184020359666,4189381800714), powerIntervalFromScaled (30450737535436061/50000000000000000:ℚ) (4835648232834,4840814771719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2867512665481,2884143694680), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3133262987144,3150142473797)⟩,⟨powerIntervalFromScaled (325042567022037971/500000000000000000:ℚ) (5320833221026,5325769676630), powerIntervalFromScaled (35269471853551061/50000000000000000:ℚ) (5996955001923,6001463519030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503)⟩,⟨powerIntervalFromScaled (303572579936737971/500000000000000000:ℚ) (4813914455132,4819089677969), powerIntervalFromScaled (33326149974176061/50000000000000000:ℚ) (5519105470940,5523928839650)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545)⟩,⟨powerIntervalFromScaled (547792624746206601/1000000000000000000:ℚ) (4140400109491,4145769511735), powerIntervalFromScaled (603686362810919341/1000000000000000000:ℚ) (4773788381378,4778979257743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3133262987144,3150142473797), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3411701366550,3428729157950)⟩,⟨powerIntervalFromScaled (647931739205706601/1000000000000000000:ℚ) (5295030215828,5299980598858), powerIntervalFromScaled (702039335265019341/1000000000000000000:ℚ) (5955272709897,5959810984478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156)⟩,⟨powerIntervalFromScaled (600738874385106601/1000000000000000000:ℚ) (4739678346395,4744882139891), powerIntervalFromScaled (659117771125419341/1000000000000000000:ℚ) (5429499222910,5434375018340)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495)⟩,⟨powerIntervalFromScaled (540409760774031053/1000000000000000000:ℚ) (4058900327497,4064282789222), powerIntervalFromScaled (23797088718211221/40000000000000000:ℚ) (4672650497321,4677878620470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3411701366550,3428729157950), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3702908089797,3719978406693)⟩,⟨powerIntervalFromScaled (642161921154231053/1000000000000000000:ℚ) (5226090158480,5231076844112), powerIntervalFromScaled (27803787737719221/40000000000000000:ℚ) (5869161411065,5873759801136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156), powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921)⟩,⟨powerIntervalFromScaled (590502684831431053/1000000000000000000:ℚ) (4621824464112,4627070095355), powerIntervalFromScaled (25916133264683221/40000000000000000:ℚ) (5294690088738,5299640654123)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105)⟩,⟨powerIntervalFromScaled (66200232098557743/125000000000000000:ℚ) (3940523458333,3945920592081), powerIntervalFromScaled (291383424311637381/500000000000000000:ℚ) (4533385699206,4538659832003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3702908089797,3719978406693), powerIntervalFromScaled (263954041/403097600:ℚ) (4006960876340,4023962464847)⟩,⟨powerIntervalFromScaled (79099870301782743/125000000000000000:ℚ) (5114830278256,5119872725853), powerIntervalFromScaled (342291362595987381/500000000000000000:ℚ) (5739576643404,5744261992270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396)⟩,⟨powerIntervalFromScaled (72057317932420243/125000000000000000:ℚ) (4461669736713,4466965122673), powerIntervalFromScaled (316452703144387381/500000000000000000:ℚ) (5116090872226,5121132707798)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467)⟩,⟨powerIntervalFromScaled (4123174826663087/8000000000000000:ℚ) (3786641676265,3792050045227), powerIntervalFromScaled (141809510834720163/250000000000000000:ℚ) (4357502111394,4362825343314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (4006960876340,4023962464847), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4323935052193,4340751326313)⟩,⟨powerIntervalFromScaled (4958950664386287/8000000000000000:ℚ) (4962437576288,4967550615099), powerIntervalFromScaled (167633501681245163/250000000000000000:ℚ) (5567834281392,5572628240651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (4469049079335087/8000000000000000:ℚ) (4260974369540,4266320140509), powerIntervalFromScaled (153538283681220163/250000000000000000:ℚ) (4895541165382,4900683032730)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449)⟩,⟨powerIntervalFromScaled (115659147525503061/250000000000000000:ℚ) (3232493368818,3237863132581), powerIntervalFromScaled (70045108607008599/125000000000000000:ℚ) (4280318429554,4285659938850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4323935052193,4340751326313), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4996937828342,5013013049582)⟩,⟨powerIntervalFromScaled (142285159622178061/250000000000000000:ℚ) (4378932456490,4384250255779), powerIntervalFromScaled (83120811266121099/125000000000000000:ℚ) (5500232452637,5505067042366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5715045581075,5729867870137)⟩,⟨powerIntervalFromScaled (124363789108303061/250000000000000000:ℚ) (3595085773489,3600495240029), powerIntervalFromScaled (75457885032658599/125000000000000000:ℚ) (4773518638160,4778709618082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848)⟩,⟨powerIntervalFromScaled (207642725244379441/500000000000000000:ℚ) (2759520091879,2764746905535), powerIntervalFromScaled (406925860885173/800000000000000:ℚ) (3714316723381,3719727220242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4996937828342,5013013049582), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5722476714838,5737283762023)⟩,⟨powerIntervalFromScaled (261559814335629441/500000000000000000:ℚ) (3870060619560,3875464015303), powerIntervalFromScaled (492290367522533/800000000000000:ℚ) (4909676868312,4914812755269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5715045581075,5729867870137), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6554573579744,6567404623523)⟩,⟨powerIntervalFromScaled (220053771260629441/500000000000000000:ℚ) (3004500026869,3009814587853), powerIntervalFromScaled (434841747303893/800000000000000:ℚ) (4093526802549,4098904006783)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (223670829652562769/500000000000000000:ℚ) (3077131216985,3082466035923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5722476714838,5737283762023), powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001)⟩,⟨powerIntervalFromScaled (380411658936783307/1000000000000000000:ℚ) (2426738816477,2431794562744), powerIntervalFromScaled (277721164258212769/500000000000000000:ℚ) (4225386127644,4230739401512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6554573579744,6567404623523), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (236116321012912769/500000000000000000:ℚ) (3331199603721,3336585831652)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001), powerIntervalFromScaled (796751069/755808000:ℚ) (11201057231851,11206967899507)⟩,⟨powerIntervalFromScaled (69932100493/10000000000000:ℚ) (6953453590,7028160215), powerIntervalFromScaled (112903050065721939/250000000000000000:ℚ) (3120265555240,3125611208284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753), powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63974787785820163/250000000000000000:ℚ) (1357538106205,1361528209777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11201057231851,11206967899507), powerIntervalFromScaled (9834744761/8565824000:ℚ) (13458200212902,13476804374749)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40882632958470163/250000000000000000:ℚ) (704418692682,707170673806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819)⟩,⟨powerIntervalFromScaled (25427577736606601/1000000000000000000:ℚ) (46087842887,46453695002), powerIntervalFromScaled (92773453610220163/250000000000000000:ℚ) (2340149391700,2345149970160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (55847060435081199/1000000000000000000:ℚ) (145951905381,146861470840), powerIntervalFromScaled (20731040547026061/50000000000000000:ℚ) (2753051892484,2758275968025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9834744761/8565824000:ℚ) (13458200212902,13476804374749), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15938211989400,15972804586675)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16702058114331061/50000000000000000:ℚ) (2005910758108,2010652493279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (170294343355281199/1000000000000000000:ℚ) (747513310622,750368162992), powerIntervalFromScaled (29109421813986061/50000000000000000:ℚ) (4526794913293,4532071069242)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653)⟩,⟨powerIntervalFromScaled (109424751620629061/500000000000000000:ℚ) (1079534498831,1083072180692), powerIntervalFromScaled (212045840453413229/500000000000000000:ℚ) (2845674485398,2850935664131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15938211989400,15972804586675), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17262627820496,17306519264599)⟩,⟨powerIntervalFromScaled (69412902734229061/500000000000000000:ℚ) (554139531330,556500637004), powerIntervalFromScaled (175317110450713229/500000000000000000:ℚ) (2153568177542,2158433623755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247)⟩,⟨powerIntervalFromScaled (192602484789229061/500000000000000000:ℚ) (2471669684211,2476752255712), powerIntervalFromScaled (310267739083113229/500000000000000000:ℚ) (4970258726713,4975368308209)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564)⟩,⟨powerIntervalFromScaled (151922582670712349/500000000000000000:ℚ) (1745924693093,1750408930612), powerIntervalFromScaled (415964051416295433/1000000000000000000:ℚ) (2766129131354,2771358719720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17262627820496,17306519264599), powerIntervalFromScaled (134919822691/102789888000:ℚ) (17946077676486,17994956322894)⟩,⟨powerIntervalFromScaled (115460143374762349/500000000000000000:ℚ) (1167879252072,1171570992947), powerIntervalFromScaled (346378029449295433/1000000000000000000:ℚ) (2115376635905,2120211554671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20735964455613,20806420709306)⟩,⟨powerIntervalFromScaled (249399310116162349/500000000000000000:ℚ) (3609319739669,3614729630988), powerIntervalFromScaled (627524468090495433/1000000000000000000:ℚ) (5052489176254,5057561319108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508)⟩,⟨powerIntervalFromScaled (32546980396111787/100000000000000000:ℚ) (1930952071054,1935624955296), powerIntervalFromScaled (441859082080719423/1000000000000000000:ℚ) (3022035073667,3027354759476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134919822691/102789888000:ℚ) (17946077676486,17994956322894), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18643740293832,18697835638479)⟩,⟨powerIntervalFromScaled (25640018152501787/100000000000000000:ℚ) (1361434088485,1365429892139), powerIntervalFromScaled (376352642877819423/1000000000000000000:ℚ) (2388896212237,2393928416963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20735964455613,20806420709306), powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636)⟩,⟨powerIntervalFromScaled (53538885943771787/100000000000000000:ℚ) (4003769052773,4009158988006), powerIntervalFromScaled (668990715593519423/1000000000000000000:ℚ) (5549069097195,5553874456331)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327)⟩,⟨powerIntervalFromScaled (345773223445116649/1000000000000000000:ℚ) (2109967235731,2114797749048), powerIntervalFromScaled (466454958621480397/1000000000000000000:ℚ) (3271656659124,3277033478112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18643740293832,18697835638479), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19355653542630,19415198262007)⟩,⟨powerIntervalFromScaled (280763908039216649/1000000000000000000:ℚ) (1555091068909,1559350424285), powerIntervalFromScaled (405237160489480397/1000000000000000000:ℚ) (2662247671998,2667430925121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403)⟩,⟨powerIntervalFromScaled (571104348959816649/1000000000000000000:ℚ) (4401086159151,4406398180451), powerIntervalFromScaled (709614050129080397/1000000000000000000:ℚ) (6049649429504,6054119718848)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193)⟩,⟨powerIntervalFromScaled (194519840845779051/500000000000000000:ℚ) (2507802841724,2512906113484), powerIntervalFromScaled (455233384604207861/1000000000000000000:ℚ) (3156990111375,3162344297204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19355653542630,19415198262007), powerIntervalFromScaled (281913135067/205579776000:ℚ) (19716965834100,19779323477459)⟩,⟨powerIntervalFromScaled (164148283740779051/500000000000000000:ℚ) (1955572596645,1960268559437), powerIntervalFromScaled (396238584530807861/1000000000000000000:ℚ) (2576083342603,2581223649900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22795187927327,22882715645331)⟩,⟨powerIntervalFromScaled (315115430284529051/500000000000000000:ℚ) (5084446664287,5089503724953), powerIntervalFromScaled (706577801318007861/1000000000000000000:ℚ) (6011762905458,6016260748446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093)⟩,⟨powerIntervalFromScaled (99665095487180457/250000000000000000:ℚ) (2599184260893,2604336492106), powerIntervalFromScaled (233031148045461727/500000000000000000:ℚ) (3267622393221,3272998517419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281913135067/205579776000:ℚ) (19716965834100,19779323477459), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20081854731114,20147084642191)⟩,⟨powerIntervalFromScaled (85031959415430457/250000000000000000:ℚ) (2059687487525,2064476069705), powerIntervalFromScaled (204671546650361727/500000000000000000:ℚ) (2701861190645,2707062803656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22795187927327,22882715645331), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472)⟩,⟨powerIntervalFromScaled (161987511746105457/250000000000000000:ℚ) (5295249420492,5300199685981), powerIntervalFromScaled (362853350864411727/500000000000000000:ℚ) (6251710665795,6256028169789)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644)⟩,⟨powerIntervalFromScaled (101985862858974561/250000000000000000:ℚ) (2688336762929,2693532204346), powerIntervalFromScaled (23827764563811021/50000000000000000:ℚ) (3375969776166,3381362046709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20081854731114,20147084642191), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20450324812334,20518486721356)⟩,⟨powerIntervalFromScaled (87918314857224561/250000000000000000:ℚ) (2162924541355,2167797313732), powerIntervalFromScaled (21108219717371021/50000000000000000:ℚ) (2826747377913,2832001339869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947)⟩,⟨powerIntervalFromScaled (166361038518299561/250000000000000000:ℚ) (5506022050149,5510853207752), powerIntervalFromScaled (37230727355326021/50000000000000000:ℚ) (6491794745116,6495918268086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355)⟩,⟨powerIntervalFromScaled (208443537045902347/500000000000000000:ℚ) (2775126698255,2780360026810), powerIntervalFromScaled (486710369274372187/1000000000000000000:ℚ) (3481890134390,3487293246771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20450324812334,20518486721356), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20822380623490,20893534644813)⟩,⟨powerIntervalFromScaled (181465558805252347/500000000000000000:ℚ) (2265120333589,2270069304690), powerIntervalFromScaled (434700595120172187/1000000000000000000:ℚ) (2950574759935,2955872613973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068)⟩,⟨powerIntervalFromScaled (341355773815452347/500000000000000000:ℚ) (5716606445607,5721306763172), powerIntervalFromScaled (763299532445672187/1000000000000000000:ℚ) (6731851536797,6735768061303)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977)⟩,⟨powerIntervalFromScaled (212744736092464107/500000000000000000:ℚ) (2859426694028,2864693000213), powerIntervalFromScaled (496525571846563229/1000000000000000000:ℚ) (3585247305221,3590656429762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20822380623490,20893534644813), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21198026677889,21272233307668)⟩,⟨powerIntervalFromScaled (186949867206464107/500000000000000000:ℚ) (2366119228437,2371136839686), powerIntervalFromScaled (446949844715663229/1000000000000000000:ℚ) (3073183273892,3078517057006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987)⟩,⟨powerIntervalFromScaled (349875315113114107/500000000000000000:ℚ) (5926849537673,5931407858360), powerIntervalFromScaled (781759893747563229/1000000000000000000:ℚ) (6971722263644,6975419391735)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856)⟩,⟨powerIntervalFromScaled (433748904724494543/1000000000000000000:ℚ) (2941115374770,2946410149499), powerIntervalFromScaled (31624936350456339/62500000000000000:ℚ) (3685910837961,3691321606671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21198026677889,21272233307668), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21577267456912,21654587570811)⟩,⟨powerIntervalFromScaled (384577467850694543/1000000000000000000:ℚ) (2465772822235,2470851942062), powerIntervalFromScaled (28681895756425089/62500000000000000:ℚ) (3194419478095,3199781714288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329)⟩,⟨powerIntervalFromScaled (716559839640594543/1000000000000000000:ℚ) (6136603008893,6141008745595), powerIntervalFromScaled (49999619140912589/62500000000000000:ℚ) (7211252716518,7214718664313)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22222698430958,22305388974721)⟩,⟨powerIntervalFromScaled (227757353102763069/500000000000000000:ℚ) (3159848864785,3165203688391), powerIntervalFromScaled (124264738946774853/250000000000000000:ℚ) (3590891447967,3596300773552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21577267456912,21654587570811), powerIntervalFromScaled (590387947441/411159552000:ℚ) (21768237259980,21847137062290)⟩,⟨powerIntervalFromScaled (204406875254113069/500000000000000000:ℚ) (2696743735937,2701943025437), powerIntervalFromScaled (112808441135999853/250000000000000000:ℚ) (3116435496353,3121780223037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25181178788987,25289574747613)⟩,⟨powerIntervalFromScaled (373494343819963069/500000000000000000:ℚ) (6522142984701,6526241048701), powerIntervalFromScaled (198869383269074853/250000000000000000:ℚ) (7151684470798,7155209016980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22222698430958,22305388974721), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266)⟩,⟨powerIntervalFromScaled (91901161535406679/200000000000000000:ℚ) (3200494266563,3205857748321), powerIntervalFromScaled (125354012858343549/250000000000000000:ℚ) (3637102580617,3642513063666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (590387947441/411159552000:ℚ) (21768237259980,21847137062290), powerIntervalFromScaled (296401322689/205579776000:ℚ) (21960107410504,22040602261431)⟩,⟨powerIntervalFromScaled (82811938115846679/200000000000000000:ℚ) (2747594883317,2752816631424), powerIntervalFromScaled (114216903887468549/250000000000000000:ℚ) (3173608420445,3178966260629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25181178788987,25289574747613), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813)⟩,⟨powerIntervalFromScaled (151070768695986679/200000000000000000:ℚ) (6629430637043,6633437042135), powerIntervalFromScaled (201071803472018549/250000000000000000:ℚ) (7268024078272,7271433506541)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22581850295360,22667567470442)⟩,⟨powerIntervalFromScaled (231705183055352563/500000000000000000:ℚ) (3240417540187,3245788787495), powerIntervalFromScaled (126421623823383821/250000000000000000:ℚ) (3682576298255,3687987077825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (21960107410504,22040602261431), powerIntervalFromScaled (39681156221/27410636800:ℚ) (22152878459893,22234983766452)⟩,⟨powerIntervalFromScaled (209616084529702563/500000000000000000:ℚ) (2798028208273,2803270863525), powerIntervalFromScaled (115607031223633821/250000000000000000:ℚ) (3230359548608,3235728908005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25628663454852,25741094508257)⟩,⟨powerIntervalFromScaled (381830419751252563/500000000000000000:ℚ) (6736520665788,6740433038048), powerIntervalFromScaled (203259799768758821/250000000000000000:ℚ) (7384190172771,7387481926534)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22581850295360,22667567470442), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741)⟩,⟨powerIntervalFromScaled (29201760966351289/62500000000000000:ℚ) (3279605407384,3284983573932), powerIntervalFromScaled (127467515766112749/250000000000000000:ℚ) (3727298465208,3732708731385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39681156221/27410636800:ℚ) (22152878459893,22234983766452), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22346550957651,22430282173526)⟩,⟨powerIntervalFromScaled (26520686994682539/62500000000000000:ℚ) (2848027459895,2853289522840), powerIntervalFromScaled (116978770310737749/250000000000000000:ℚ) (3286672003269,3292051344044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25628663454852,25741094508257), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853)⟩,⟨powerIntervalFromScaled (48244343213176289/62500000000000000:ℚ) (6843396046595,6847212082044), powerIntervalFromScaled (205433321968912749/250000000000000000:ℚ) (7500165118833,7503336715049)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22944083735272,23032880649198)⟩,⟨powerIntervalFromScaled (47095903167879113/100000000000000000:ℚ) (3318044910774,3323429195633), powerIntervalFromScaled (102793306521968707/200000000000000000:ℚ) (3771255260867,3776664253857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22346550957651,22430282173526), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22541125451389,22626498076797)⟩,⟨powerIntervalFromScaled (42935596705189113/100000000000000000:ℚ) (2897576736471,2902856759114), powerIntervalFromScaled (94665655073948707/200000000000000000:ℚ) (3342529244912,3347917085124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26080366760448,26196908139111)⟩,⟨powerIntervalFromScaled (78009961681289113/100000000000000000:ℚ) (6950039996675,6953757460868), powerIntervalFromScaled (166073856320228707/200000000000000000:ℚ) (7615931519236,7618980548016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22944083735272,23032880649198), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405)⟩,⟨powerIntervalFromScaled (118650683166625863/250000000000000000:ℚ) (3355723408883,3361113055575), powerIntervalFromScaled (258987841959587537/500000000000000000:ℚ) (3814433174895,3819840184102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22541125451389,22626498076797), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22736602486842,22823632068398)⟩,⟨powerIntervalFromScaled (108576726069550863/250000000000000000:ℚ) (2946660476232,2951957061471), powerIntervalFromScaled (239333750059237537/500000000000000000:ℚ) (3397915063508,3403309976537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26080366760448,26196908139111), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153)⟩,⟨powerIntervalFromScaled (197057758796025863/250000000000000000:ℚ) (7056435969152,7060052696764), powerIntervalFromScaled (419473491796987537/500000000000000000:ℚ) (7731472209564,7734396333780)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23309402173946,23401332225523)⟩,⟨powerIntervalFromScaled (478159078247904043/1000000000000000000:ℚ) (3392628571439,3398022867008), powerIntervalFromScaled (521897299067010457/1000000000000000000:ℚ) (3856819002688,3862223365787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22736602486842,22823632068398), powerIntervalFromScaled (604876135063/411159552000:ℚ) (22932982607880,23021684738462)⟩,⟨powerIntervalFromScaled (439183615267104043/1000000000000000000:ℚ) (2995263448641,3000575249684), powerIntervalFromScaled (483932550360910457/1000000000000000000:ℚ) (3452813570405,3458214184364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26536293851209,26657021226739)⟩,⟨powerIntervalFromScaled (796303567830704043/1000000000000000000:ℚ) (7162567647674,7166081542085), powerIntervalFromScaled (847466199188610457/1000000000000000000:ℚ) (7846770253032,7849567207907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23309402173946,23401332225523), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285)⟩,⟨powerIntervalFromScaled (240813935063899/500000000000000:ℚ) (3428748374935,3434146648999), powerIntervalFromScaled (525731162172945897/1000000000000000000:ℚ) (3898399841080,3903800943076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (22932982607880,23021684738462), powerIntervalFromScaled (607290833/411159552:ℚ) (23130266356524,23220656675138)⟩,⟨powerIntervalFromScaled (221992956760599/500000000000000:ℚ) (3043370746171,3048696465940), powerIntervalFromScaled (489123222958245897/1000000000000000000:ℚ) (3507209190677,3512614187812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26536293851209,26657021226739), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279)⟩,⟨powerIntervalFromScaled (402158518927049/500000000000000:ℚ) (7268418941260,7271827974132), powerIntervalFromScaled (855926735672345897/1000000000000000000:ℚ) (7961808935511,7964476528215)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23677809013243,23772925891014)⟩,⟨powerIntervalFromScaled (60626113982295373/125000000000000000:ℚ) (3464071098444,3469472722244), powerIntervalFromScaled (264738529681969913/500000000000000000:ℚ) (3939163084300,3944560356581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23130266356524,23220656675138), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23328454272959,23420548464609)⟩,⟨powerIntervalFromScaled (56089201792245373/125000000000000000:ℚ) (3090967776549,3096306167075), powerIntervalFromScaled (247119658361719913/500000000000000000:ℚ) (3561086655887,3566494771969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853)⟩,⟨powerIntervalFromScaled (101533908764620373/125000000000000000:ℚ) (7373973979380,7377276190222), powerIntervalFromScaled (432164201123919913/500000000000000000:ℚ) (8076571760781,8079107870015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23677809013243,23772925891014), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624)⟩,⟨powerIntervalFromScaled (488302008804378061/1000000000000000000:ℚ) (3498585319679,3503989705119), powerIntervalFromScaled (6664184734207941/12500000000000000:ℚ) (3979096420137,3984489339517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23328454272959,23420548464609), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23527546895548,23621360691100)⟩,⟨powerIntervalFromScaled (453366534775978061/1000000000000000000:ℚ) (3138040255431,3143390117232), powerIntervalFromScaled (6241007904802941/12500000000000000:ℚ) (3614430997235,3619841020938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226)⟩,⟨powerIntervalFromScaled (820166091209178061/1000000000000000000:ℚ) (7479217107221,7482410602965), powerIntervalFromScaled (10908387624960441/12500000000000000:ℚ) (8191042445981,8193445021558)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24049307633922,24147665314636)⟩,⟨powerIntervalFromScaled (491506968110480233/1000000000000000000:ℚ) (3532279911278,3537686509955), powerIntervalFromScaled (134176027580295571/250000000000000000:ℚ) (4018187826326,4023575914083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23527546895548,23621360691100), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23727544760844,23823093936898)⟩,⟨powerIntervalFromScaled (457944493622380233/1000000000000000000:ℚ) (3184574199487,3189934380941), powerIntervalFromScaled (126061743136845571/250000000000000000:ℚ) (3667227539078,3672638311343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868)⟩,⟨powerIntervalFromScaled (828001329415980233/1000000000000000000:ℚ) (7584132881186,7587215835746), powerIntervalFromScaled (220238592961095571/250000000000000000:ℚ) (8305204917237,8307471979659)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24049307633922,24147665314636), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185)⟩,⟨powerIntervalFromScaled (494623598668146507/1000000000000000000:ℚ) (3565144037305,3570552339530), powerIntervalFromScaled (540184846046190079/1000000000000000000:ℚ) (4056425567139,4061808388040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23727544760844,23823093936898), powerIntervalFromScaled (51412468729/34263296000:ℚ) (23928448403603,24025748782363)⟩,⟨powerIntervalFromScaled (462447311360346507/1000000000000000000:ℚ) (3230555919852,3235925316548), powerIntervalFromScaled (509138141663990079/1000000000000000000:ℚ) (3719461892792,3724872306188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968)⟩,⟨powerIntervalFromScaled (835776814685446507/1000000000000000000:ℚ) (7688706064548,7691676718376), powerIntervalFromScaled (889178302524490079/1000000000000000000:ℚ) (8419043305481,8421172945516)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24423901395922,24525554143026)⟩,⟨powerIntervalFromScaled (19906068443404743/40000000000000000:ℚ) (3597167149967,3602576683783), powerIntervalFromScaled (21743071188161217/40000000000000000:ℚ) (4093798190163,4099175351486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (23928448403603,24025748782363), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24130258356799,24229325805941)⟩,⟨powerIntervalFromScaled (18674992405552743/40000000000000000:ℚ) (3275972015941,3281349570035), powerIntervalFromScaled (20558157839821217/40000000000000000:ℚ) (3771119950948,3776528949017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452)⟩,⟨powerIntervalFromScaled (33739695143956743/40000000000000000:ℚ) (7792921623310,7795778282959), powerIntervalFromScaled (35893704741865217/40000000000000000:ℚ) (8532541942440,8534532320683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24423901395922,24525554143026), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550)⟩,⟨powerIntervalFromScaled (500591117654163649/1000000000000000000:ℚ) (3628338986519,3633749316708), powerIntervalFromScaled (34179981682377691/62500000000000000:ℚ) (4130294523269,4135665673812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24130258356799,24229325805941), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24332975151636,24433825584182)⟩,⟨powerIntervalFromScaled (471226813741863649/1000000000000000000:ℚ) (3320809369590,3326194069138), powerIntervalFromScaled (32418387098827691/62500000000000000:ℚ) (3822187881800,3827594458398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998)⟩,⟨powerIntervalFromScaled (851147854339963649/1000000000000000000:ℚ) (7896764722217,7899505759885), powerIntervalFromScaled (56590446135177691/62500000000000000:ℚ) (8645685356772,8647534703217)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24801593638641,24906596000786)⟩,⟨powerIntervalFromScaled (1258604080808349/2500000000000000:ℚ) (3658649566364,3664060293444), powerIntervalFromScaled (550093425109243287/1000000000000000000:ℚ) (4165903671749,4171268500838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24332975151636,24433825584182), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24536599317560,24639248691750)⟩,⟨powerIntervalFromScaled (1188757868898849/2500000000000000:ℚ) (3365055139515,3370446017806), powerIntervalFromScaled (523358694205643287/1000000000000000000:ℚ) (3872652124046,3878055322671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053)⟩,⟨powerIntervalFromScaled (2146857691664349/2500000000000000:ℚ) (8000220720934,8002844574015), powerIntervalFromScaled (913491681335943287/1000000000000000000:ℚ) (8758458270370,8760164883965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24801593638641,24906596000786), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414)⟩,⟨powerIntervalFromScaled (101240614133417127/200000000000000000:ℚ) (3688089188328,3693499947551), powerIntervalFromScaled (553217733465257311/1000000000000000000:ℚ) (4200615015633,4205973252115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24536599317560,24639248691750), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24741131382272,24845595701436)⟩,⟨powerIntervalFromScaled (95940727711797127/200000000000000000:ℚ) (3408696756053,3414092890928), powerIntervalFromScaled (527947259367457311/1000000000000000000:ℚ) (3922499381866,3927898294982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851)⟩,⟨powerIntervalFromScaled (173255576375737127/200000000000000000:ℚ) (8103275170379,8105780341009), powerIntervalFromScaled (921476069708957311/1000000000000000000:ℚ) (8870845594807,8872407843016)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25182387681204,25290794490773)⟩,⟨powerIntervalFromScaled (508875249857753433/1000000000000000000:ℚ) (3716648428119,3722058888452), powerIntervalFromScaled (556252432909772417/1000000000000000000:ℚ) (4234418207162,4239769618400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24741131382272,24845595701436), powerIntervalFromScaled (629023114433/411159552000:ℚ) (24946571871741,25052867184174)⟩,⟨powerIntervalFromScaled (483828115256853433/1000000000000000000:ℚ) (3451721916191,3457122429358), powerIntervalFromScaled (532459702249872417/1000000000000000000:ℚ) (3971716620214,3977110388562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424)⟩,⟨powerIntervalFromScaled (873752107798553433/1000000000000000000:ℚ) (8205913809200,8208298863794), powerIntervalFromScaled (929400126574872417/1000000000000000000:ℚ) (8982832427919,8984248746274)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25182387681204,25290794490773), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869)⟩,⟨powerIntervalFromScaled (102291597727742979/200000000000000000:ℚ) (3744318135945,3749727999052), powerIntervalFromScaled (139799331517884033/250000000000000000:ℚ) (4267303168409,4272647559261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (24946571871741,25052867184174), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25152921310216,25261063709053)⟩,⟨powerIntervalFromScaled (97575281538482979/200000000000000000:ℚ) (3494118578855,3499522635189), powerIntervalFromScaled (134223959422484033/250000000000000000:ℚ) (4020291060329,4025678872237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623)⟩,⟨powerIntervalFromScaled (176233118747262979/200000000000000000:ℚ) (8308122560390,8310386129186), powerIntervalFromScaled (234315919211734033/250000000000000000:ℚ) (9094404050513,9095672942165)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869), powerIntervalFromScaled (12724866757/8223191040:ℚ) (25566286822733,25678153194385)⟩,⟨powerIntervalFromScaled (128487776824111089/250000000000000000:ℚ) (3771089434286,3776498433499), powerIntervalFromScaled (562052217256261819/1000000000000000000:ℚ) (4299260089067,4304597300862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25152921310216,25261063709053), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25360180220239,25470185843329)⟩,⟨powerIntervalFromScaled (122962086850086089/250000000000000000:ℚ) (3535874960423,3541281767270), powerIntervalFromScaled (541255482150661819/1000000000000000000:ℚ) (4068210175500,4073591266181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29360839648424,29508296492130)⟩,⟨powerIntervalFromScaled (222129545116711089/250000000000000000:ℚ) (8409887528025,8412028304615), powerIntervalFromScaled (945066547030761819/1000000000000000000:ℚ) (9205545923214,9206665958480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (25566286822733,25678153194385), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687)⟩,⟨powerIntervalFromScaled (258177213817684473/500000000000000000:ℚ) (3796953715838,3802361615124), powerIntervalFromScaled (564816912417232123/1000000000000000000:ℚ) (4330279424359,4335609333871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25360180220239,25470185843329), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25568349122654,25680234152440)⟩,⟨powerIntervalFromScaled (247871883692984473/500000000000000000:ℚ) (3576979530505,3582388336966), powerIntervalFromScaled (545538453692532123/1000000000000000000:ℚ) (4115461687020,4120835337863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29360839648424,29508296492130), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473)⟩,⟨powerIntervalFromScaled (447904855102234473/500000000000000000:ℚ) (8511194994148,8513211735012), powerIntervalFromScaled (952808565195832123/1000000000000000000:ℚ) (9316243683418,9317213499324)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687), powerIntervalFromScaled (320352457051/205579776000:ℚ) (25953294342603,26068675671836)⟩,⟨powerIntervalFromScaled (51866777295150403/100000000000000000:ℚ) (3821902641583,3827309234503), powerIntervalFromScaled (17734100597756061/31250000000000000:ℚ) (4360351893108,4365674411513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25568349122654,25680234152440), powerIntervalFromScaled (12523174631/8061952000:ℚ) (25777428536623,25891209200017)⟩,⟨powerIntervalFromScaled (49956250209910403/100000000000000000:ℚ) (3617421007904,3622831104123), powerIntervalFromScaled (8589758936660843/15625000000000000:ℚ) (4162033560353,4167399098209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29846474408549,29998659090045)⟩,⟨powerIntervalFromScaled (90304002657720403/100000000000000000:ℚ) (8612031415742,8613922939778), powerIntervalFromScaled (15007649389829593/15625000000000000:ℚ) (9426483142367,9427301442195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (320352457051/205579776000:ℚ) (25953294342603,26068675671836), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26147964763885,26265124432594)⟩,⟨powerIntervalFromScaled (52089096800861849/100000000000000000:ℚ) (3845928139028,3851333247687), powerIntervalFromScaled (142518736638969749/250000000000000000:ℚ) (4389468475919,4394783547755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (25777428536623,25891209200017), powerIntervalFromScaled (320548302059/205579776000:ℚ) (25987418979635,26103111547895)⟩,⟨powerIntervalFromScaled (50330438741061849/100000000000000000:ℚ) (3657188356819,3662599073258), powerIntervalFromScaled (138468414521494749/250000000000000000:ℚ) (4207914001485,4213270797947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29846474408549,29998659090045), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114)⟩,⟨powerIntervalFromScaled (91020897460321849/100000000000000000:ℚ) (8712383421843,8714148609895), powerIntervalFromScaled (242027341351969749/250000000000000000:ℚ) (9536250282328,9536915835150)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26147964763885,26265124432594), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541)⟩,⟨powerIntervalFromScaled (505521339908592653/1000000000000000000:ℚ) (3680814313115,3686225096631), powerIntervalFromScaled (296185639622263199/500000000000000000:ℚ) (4643268079766,4648506423932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (25987418979635,26103111547895), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26410135014458,26529700383009)⟩,⟨powerIntervalFromScaled (489466761483592653/1000000000000000000:ℚ) (3510818813724,3516224057633), powerIntervalFromScaled (289650698745663199/500000000000000000:ℚ) (4493943778448,4499229807920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299)⟩,⟨powerIntervalFromScaled (899813901562592653/1000000000000000000:ℚ) (8566992213286,8568939881572), powerIntervalFromScaled (500283051760163199/500000000000000000:ℚ) (10008282970002,10008295166655)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26934433643245,27058846551967)⟩,⟨powerIntervalFromScaled (101835626581982583/200000000000000000:ℚ) (3719889937806,3725300343786), powerIntervalFromScaled (597242814865923361/1000000000000000000:ℚ) (4699320752801,4704539363319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26410135014458,26529700383009), powerIntervalFromScaled (325377697933/205579776000:ℚ) (26836501334036,26960005117068)⟩,⟨powerIntervalFromScaled (99245507720482583/200000000000000000:ℚ) (3582094815581,3587503822148), powerIntervalFromScaled (587358671376023361/1000000000000000000:ℚ) (4585815596215,4591073135001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288)⟩,⟨powerIntervalFromScaled (182701258257182583/200000000000000000:ℚ) (8758663502573,8760369854461), powerIntervalFromScaled (1015715857898023361/1000000000000000000:ℚ) (10230751263945,10231094798310)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26934433643245,27058846551967), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058)⟩,⟨powerIntervalFromScaled (512470745344157883/1000000000000000000:ℚ) (3755185891739,3760595437957), powerIntervalFromScaled (601749217297126617/1000000000000000000:ℚ) (4751361869053,4756561278594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (26836501334036,26960005117068), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27266522019266,27394030181438)⟩,⟨powerIntervalFromScaled (502677514423257883/1000000000000000000:ℚ) (3650516566013,3655927222955), powerIntervalFromScaled (595105237935126617/1000000000000000000:ℚ) (4674699160304,4679926560658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314)⟩,⟨powerIntervalFromScaled (926949949048657883/1000000000000000000:ℚ) (8948157645321,8949619368548), powerIntervalFromScaled (1030618465122726617/1000000000000000000:ℚ) (10451094405167,10451773142380)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27733381321219,27865272938006)⟩,⟨powerIntervalFromScaled (128849461990164691/250000000000000000:ℚ) (3786652382710,3792060751206), powerIntervalFromScaled (302944512631472269/500000000000000000:ℚ) (4799329502554,4804510472166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27266522019266,27394030181438), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27700201125383,27831779979946)⟩,⟨powerIntervalFromScaled (127203861640089691/250000000000000000:ℚ) (3716008508379,3721418978951), powerIntervalFromScaled (301269864728472269/500000000000000000:ℚ) (4760509652019,4765705599613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032)⟩,⟨powerIntervalFromScaled (235035926081114691/250000000000000000:ℚ) (9135376436242,9136590682791), powerIntervalFromScaled (522636317682772269/500000000000000000:ℚ) (10669207577686,10670224870948)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27733381321219,27865272938006), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (258979066060837231/500000000000000000:ℚ) (3814243805013,3819650824495), powerIntervalFromScaled (609660800243916579/1000000000000000000:ℚ) (4843165706379,4848329208145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27700201125383,27831779979946), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (257320056269037231/500000000000000000:ℚ) (3778498696960,3783907407647), powerIntervalFromScaled (609660800243916579/1000000000000000000:ℚ) (4843165706379,4848329208145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (476543203014937231/500000000000000000:ℚ) (9320224139201,9321188517444), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T12Pack4Fast.wy smallRowParametersB5T12Pack4Fast.wz smallRowParametersB5T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6516459273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3864691273129/8000000000000:ℚ)):ℝ)*|v|^p+(((54511/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7063393273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4221217273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-16597/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6250207273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5465607273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-749/12500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6973878273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4617854273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-47267/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB5T9Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB5T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB5T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB5T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
