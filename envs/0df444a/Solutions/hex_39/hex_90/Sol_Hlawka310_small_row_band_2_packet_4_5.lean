-- Prove2me | solution 1 for Hlawka310.small_row_band_2_packet_4_5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:59:14.07902+00:00
-- url     : https://prove2.me/submissions/c5aa25a8-b4ba-4a68-b25b-72cb94d94c0c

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

def smallRowParametersB2T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(5623228273129/8000000000000:ℚ),(5183212273129/8000000000000:ℚ),(29443/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (747574441/6424368000:ℚ) (102377658767,104603677551)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263379335741044931/500000000000000000:ℚ) (3893108027391,3898638419910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (332295980713,337649635380)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (102377658767,104603677551), powerIntervalFromScaled (2978362567/12848736000:ℚ) (444323771450,450866924946)⟩,⟨powerIntervalFromScaled (117450526670176279/250000000000000000:ℚ) (3289711897743,3295220074247), powerIntervalFromScaled (703057558982742599/1000000000000000000:ℚ) (5954108846358,5958756178796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (332295980713,337649635380), powerIntervalFromScaled (649651937/2141456000:ℚ) (788132923442,797590099201)⟩,⟨powerIntervalFromScaled (108782447313801279/250000000000000000:ℚ) (2938705013719,2944125296734), powerIntervalFromScaled (680065726788142599/1000000000000000000:ℚ) (5669770216676,5674613433986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525), powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176)⟩,⟨powerIntervalFromScaled (102322140464426279/250000000000000000:ℚ) (2685497212292,2690815271572), powerIntervalFromScaled (669241344064242599/1000000000000000000:ℚ) (5537458456248,5542385577505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (444323771450,450866924946), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (605141441779350969/1000000000000000000:ℚ) (4774844194636,4780158450800), powerIntervalFromScaled (206406993956967783/250000000000000000:ℚ) (7542785524385,7545986842828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (788132923442,797590099201), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (564568818573050969/1000000000000000000:ℚ) (4311240126554,4316701785328), powerIntervalFromScaled (197811765157167783/250000000000000000:ℚ) (7085102273755,7088777027039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (517015234009950969/1000000000000000000:ℚ) (3787593877770,3793131208485), powerIntervalFromScaled (191393501849917783/250000000000000000:ℚ) (6749384217454,6753378132513)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1245633758068,1257874645076)⟩,⟨powerIntervalFromScaled (185620233139726071/250000000000000000:ℚ) (6451902674978,6456158454359), powerIntervalFromScaled (49879081638871349/62500000000000000:ℚ) (7175136117224,7178721161918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (649651937/1511616000:ℚ) (1655006175122,1669041848227)⟩,⟨powerIntervalFromScaled (175341053060951071/250000000000000000:ℚ) (5933015589598,5937678166926), powerIntervalFromScaled (47356109693533849/62500000000000000:ℚ) (6647440999098,6651526916800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055)⟩,⟨powerIntervalFromScaled (161822176015251071/250000000000000000:ℚ) (5272217574044,5277298457381), powerIntervalFromScaled (44394846234833849/62500000000000000:ℚ) (6044814549786,6049395050266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1245633758068,1257874645076), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1458077259571,1471317666381)⟩,⟨powerIntervalFromScaled (47144373447510897/62500000000000000:ℚ) (6603745788017,6607870422632), powerIntervalFromScaled (809273416609918553/1000000000000000000:ℚ) (7323926701761,7327359780962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1511616000:ℚ) (1655006175122,1669041848227), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519)⟩,⟨powerIntervalFromScaled (44564774690398397/62500000000000000:ℚ) (6078896692277,6083451550401), powerIntervalFromScaled (768336174904518553/1000000000000000000:ℚ) (6785252855121,6789213846787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055), powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022)⟩,⟨powerIntervalFromScaled (40749668556004647/62500000000000000:ℚ) (5328725372505,5333775146764), powerIntervalFromScaled (714425139894618553/1000000000000000000:ℚ) (6096328950022,6100870581488)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1458077259571,1471317666381), powerIntervalFromScaled (437175413/1007744000:ℚ) (1688343195444,1702502180245)⟩,⟨powerIntervalFromScaled (76197738923109091/100000000000000000:ℚ) (6702771097497,6706807369756), powerIntervalFromScaled (816335921726863913/1000000000000000000:ℚ) (7418184615631,7421519068667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723)⟩,⟨powerIntervalFromScaled (72094042728329091/100000000000000000:ℚ) (6178325500794,6182803915810), powerIntervalFromScaled (775215866108063913/1000000000000000000:ℚ) (6874854744904,6878732249877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126)⟩,⟨powerIntervalFromScaled (65248521364299091/100000000000000000:ℚ) (5334626417015,5339672890455), powerIntervalFromScaled (714325034832963913/1000000000000000000:ℚ) (6095071843492,6099614431293)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1688343195444,1702502180245), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1810210043237,1824793858408)⟩,⟨powerIntervalFromScaled (155633261202271407/200000000000000000:ℚ) (6913396881043,6917237932969), powerIntervalFromScaled (806577175915471391/1000000000000000000:ℚ) (7288044051281,7291514198105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2216752149272,2232486743539)⟩,⟨powerIntervalFromScaled (147479403499651407/200000000000000000:ℚ) (6386991905009,6391302114850), powerIntervalFromScaled (765667959133871391/1000000000000000000:ℚ) (6750603243754,6754596044579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2938848565129,2955793084219)⟩,⟨powerIntervalFromScaled (133013276686051407/200000000000000000:ℚ) (5486694123774,5491652180781), powerIntervalFromScaled (697345004815371391/1000000000000000000:ℚ) (5883046310894,5887744552187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1810210043237,1824793858408), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1936591888796,1951575455489)⟩,⟨powerIntervalFromScaled (778815772016469759/1000000000000000000:ℚ) (6921890244133,6925723219561), powerIntervalFromScaled (161414383429199081/200000000000000000:ℚ) (7294624033422,7298087402815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2216752149272,2232486743539), powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662)⟩,⟨powerIntervalFromScaled (738414642199169759/1000000000000000000:ℚ) (6399967959416,6404267367277), powerIntervalFromScaled (153283541308499081/200000000000000000:ℚ) (6760333764567,6764317659486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2938848565129,2955793084219), powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872)⟩,⟨powerIntervalFromScaled (662095674578169759/1000000000000000000:ℚ) (5450663942199,5455643527784), powerIntervalFromScaled (138841612991359081/200000000000000000:ℚ) (5844140172667,5848865740334)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1936591888796,1951575455489), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2067507370071,2082864077503)⟩,⟨powerIntervalFromScaled (778430567927783611/1000000000000000000:ℚ) (6916852351314,6920690119261), powerIntervalFromScaled (161306368279421793/200000000000000000:ℚ) (7287441204366,7290911971680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2465920891790,2482182435299)⟩,⟨powerIntervalFromScaled (738498732148183611/1000000000000000000:ℚ) (6401040594471,6405339107641), powerIntervalFromScaled (153246669983681793/200000000000000000:ℚ) (6757940694315,6761926781456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3269182834418,3286388014289)⟩,⟨powerIntervalFromScaled (658078174249183611/1000000000000000000:ℚ) (5402058972086,5407067031940), powerIntervalFromScaled (138004550786501793/200000000000000000:ℚ) (5792360557980,5797121889371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2067507370071,2082864077503), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2202974625842,2218676367131)⟩,⟨powerIntervalFromScaled (777011883825231331/1000000000000000000:ℚ) (6898308228947,6902163590255), powerIntervalFromScaled (804958304154507863/1000000000000000000:ℚ) (7266526614397,7270018861949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2465920891790,2482182435299), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812)⟩,⟨powerIntervalFromScaled (737651104257131331/1000000000000000000:ℚ) (6390231054904,6394538572008), powerIntervalFromScaled (765116951982607863/1000000000000000000:ℚ) (6743454917733,6747454247665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3269182834418,3286388014289), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035)⟩,⟨powerIntervalFromScaled (653015363234831331/1000000000000000000:ℚ) (5341006608382,5346049501940), powerIntervalFromScaled (684790757719807863/1000000000000000000:ℚ) (5727839727682,5732644648299)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2202974625842,2218676367131), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2343011323611,2359028529739)⟩,⟨powerIntervalFromScaled (774561060226333143/1000000000000000000:ℚ) (6866310264878,6870195807272), powerIntervalFromScaled (50147052191106613/62500000000000000:ℚ) (7231938547457,7235466119841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194)⟩,⟨powerIntervalFromScaled (735873704180833143/1000000000000000000:ℚ) (6367583437857,6371909730367), powerIntervalFromScaled (47691920286556613/62500000000000000:ℚ) (6716930056915,6720953514349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3618240291378,3635550549909)⟩,⟨powerIntervalFromScaled (646908858209333143/1000000000000000000:ℚ) (5267664955119,5272748305277), powerIntervalFromScaled (42407119970812863/62500000000000000:ℚ) (5650740286317,5655595859692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2343011323611,2359028529739), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2487634685154,2503936357218)⟩,⟨powerIntervalFromScaled (154215918921512937/200000000000000000:ℚ) (6820938297705,6824866251251), powerIntervalFromScaled (2495991080941403/3125000000000000:ℚ) (7183762622260,7187338982117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838)⟩,⟨powerIntervalFromScaled (146633722849112937/200000000000000000:ℚ) (6333164705853,6337519300267), powerIntervalFromScaled (2375303244907653/3125000000000000:ℚ) (6678442505079,6682500691314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3618240291378,3635550549909), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876)⟩,⟨powerIntervalFromScaled (127952083868352937/200000000000000000:ℚ) (5182223340303,5187351883388), powerIntervalFromScaled (4194964057028431/6250000000000000:ℚ) (5561255675928,5566168053846)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2487634685154,2503936357218), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2636861510021,2653415249892)⟩,⟨powerIntervalFromScaled (766569149309991117/1000000000000000000:ℚ) (6762299794462,6766281887404), powerIntervalFromScaled (397026570189277073/500000000000000000:ℚ) (7122111979249,7125750063475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650)⟩,⟨powerIntervalFromScaled (729538062634191117/1000000000000000000:ℚ) (6287064770508,6291456831183), powerIntervalFromScaled (378099217015577073/500000000000000000:ℚ) (6628091529453,6632194645533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876), powerIntervalFromScaled (889928211/1370531840:ℚ) (3986137261422,4003387151136)⟩,⟨powerIntervalFromScaled (631571959185591117/1000000000000000000:ℚ) (5084902966487,5090080402477), powerIntervalFromScaled (331416966847027073/500000000000000000:ℚ) (5459610796821,5464585069861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2636861510021,2653415249892), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2790708197180,2807480236697)⟩,⟨powerIntervalFromScaled (380515780517822933/500000000000000000:ℚ) (6690530119845,6694577434787), powerIntervalFromScaled (788362925839197991/1000000000000000000:ℚ) (7047127556883,7050839633256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579)⟩,⟨powerIntervalFromScaled (362492217023722933/500000000000000000:ℚ) (6229396648851,6233834861472), powerIntervalFromScaled (751377635434097991/1000000000000000000:ℚ) (6565999445728,6570157176328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1370531840:ℚ) (3986137261422,4003387151136), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4177185642013,4194340316415)⟩,⟨powerIntervalFromScaled (311172776531922933/500000000000000000:ℚ) (4975957709064,4981186552080), powerIntervalFromScaled (653435350699097991/1000000000000000000:ℚ) (5346062766437,5351102814879)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2790708197180,2807480236697), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3112324869752,3129426861862)⟩,⟨powerIntervalFromScaled (73814076539325097/100000000000000000:ℚ) (6396474839516,6400777159137), powerIntervalFromScaled (789761661790934071/1000000000000000000:ℚ) (7065536211372,7069230233289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579), powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227)⟩,⟨powerIntervalFromScaled (70437586485675097/100000000000000000:ℚ) (5970546989775,5975182363825), powerIntervalFromScaled (753750399372734071/1000000000000000000:ℚ) (6596537333843,6600668313944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4177185642013,4194340316415), powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356)⟩,⟨powerIntervalFromScaled (59204561404385097/100000000000000000:ℚ) (4623549701329,4628919841719), powerIntervalFromScaled (651113917307634071/1000000000000000000:ℚ) (5318134619859,5323190293528)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3112324869752,3129426861862), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3811678037308,3828977376577)⟩,⟨powerIntervalFromScaled (171278280877752167/250000000000000000:ℚ) (5731808433069,5736610703913), powerIntervalFromScaled (784565462844591743/1000000000000000000:ℚ) (6997227144078,7000987796627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356)⟩,⟨powerIntervalFromScaled (164295957683277167/250000000000000000:ℚ) (5391257929664,5396272227989), powerIntervalFromScaled (750818392267791743/1000000000000000000:ℚ) (6558808504427,6562972503104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356), powerIntervalFromScaled (3856355581/5139494400:ℚ) (5423713207119,5439314248500)⟩,⟨powerIntervalFromScaled (131019859079677167/250000000000000000:ℚ) (3864001354044,3869534095301), powerIntervalFromScaled (638442950505291743/1000000000000000000:ℚ) (5166525251438,5171661868402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3811678037308,3828977376577), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4586624840599,4603439634034)⟩,⟨powerIntervalFromScaled (126983125516686319/200000000000000000:ℚ) (5124571230549,5129729072760), powerIntervalFromScaled (733075733399374469/1000000000000000000:ℚ) (6331983980639,6336339540961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044)⟩,⟨powerIntervalFromScaled (122908283896486319/200000000000000000:ℚ) (4884399071283,4889668345810), powerIntervalFromScaled (705136785201074469/1000000000000000000:ℚ) (5980041623121,5984670059017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/5139494400:ℚ) (5423713207119,5439314248500), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6351116696335,6364666894006)⟩,⟨powerIntervalFromScaled (91758580317246319/200000000000000000:ℚ) (3176888122786,3182374501924), powerIntervalFromScaled (571872216418274469/1000000000000000000:ℚ) (4393568405638,4399009145371)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4586624840599,4603439634034), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (334513757970162769/500000000000000000:ℚ) (5534854830563,5539783555549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (324314937887862769/500000000000000000:ℚ) (5288302183293,5293374303928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6351116696335,6364666894006), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (246289165183362769/500000000000000000:ℚ) (3527089521350,3532624771669)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036)⟩,⟨powerIntervalFromScaled (102194390241/2500000000000:ℚ) (90474899306,91117759655), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114)⟩,⟨powerIntervalFromScaled (518081680443/5000000000000:ℚ) (355637530458,357427500799), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (479295759864434071/1000000000000000000:ℚ) (3388011701260,3393534114067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90788076042648929/250000000000000000:ℚ) (2252078491997,2257135992740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (815375261469434071/1000000000000000000:ℚ) (7405340721745,7408688720364)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (34137785149/25697472000:ℚ) (18259600491428,18311533701282)⟩,⟨powerIntervalFromScaled (3143168706373329/15625000000000000:ℚ) (944131339890,947490227155), powerIntervalFromScaled (111458430775267783/250000000000000000:ℚ) (3045709247319,3051162684310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (649651937/513949440:ℚ) (16433570105277,16472121053357)⟩,⟨powerIntervalFromScaled (725357170454579/15625000000000000:ℚ) (109101777738,109846041158), powerIntervalFromScaled (65473114577142783/250000000000000000:ℚ) (1392043175749,1396179633404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597)⟩,⟨powerIntervalFromScaled (4177466075063227/7812500000000000:ℚ) (3979962562390,3985484009482), powerIntervalFromScaled (199615981858142783/250000000000000000:ℚ) (7180411111631,7183990847512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (34137785149/25697472000:ℚ) (18259600491428,18311533701282), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19982474447839,20047832411693)⟩,⟨powerIntervalFromScaled (281923119750250969/1000000000000000000:ℚ) (1551523571037,1555879964311), powerIntervalFromScaled (545999698088097619/1000000000000000000:ℚ) (4104181464993,4109685177341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16433570105277,16472121053357), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180)⟩,⟨powerIntervalFromScaled (99320081135150969/1000000000000000000:ℚ) (334149904942,335863220968), powerIntervalFromScaled (331948224036797619/1000000000000000000:ℚ) (1973150159555,1977974772749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988)⟩,⟨powerIntervalFromScaled (631753498335150969/1000000000000000000:ℚ) (5087054154153,5092230539486), powerIntervalFromScaled (915270536917597619/1000000000000000000:ℚ) (8778340970181,8780062273623)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19982474447839,20047832411693), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21787608987226,21867790307700)⟩,⟨powerIntervalFromScaled (9024568587328221/25000000000000000:ℚ) (2232305506604,2237348292303), powerIntervalFromScaled (644694355629442599/1000000000000000000:ℚ) (5241148285081,5246245885439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369)⟩,⟨powerIntervalFromScaled (3714388111953221/25000000000000000:ℚ) (604444405924,607002000972), powerIntervalFromScaled (398542570596342599/1000000000000000000:ℚ) (2582375518293,2587641827393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305)⟩,⟨powerIntervalFromScaled (18179306688503221/25000000000000000:ℚ) (6257082579845,6261498735066), powerIntervalFromScaled (1030692619089942599/1000000000000000000:ℚ) (10454255109290,10454955023801)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21787608987226,21867790307700), powerIntervalFromScaled (25230546241/17131648000:ℚ) (22721150716692,22809281108850)⟩,⟨powerIntervalFromScaled (245569771982124663/500000000000000000:ℚ) (3511937980671,3517472238960), powerIntervalFromScaled (322784589996071949/500000000000000000:ℚ) (5251618391998,5256710389713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967)⟩,⟨powerIntervalFromScaled (123487318139324663/500000000000000000:ℚ) (1276931545812,1280892299780), powerIntervalFromScaled (191308413301921949/500000000000000000:ℚ) (2431950114786,2437129743954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460)⟩,⟨powerIntervalFromScaled (436883478502124663/500000000000000000:ℚ) (8198832995945,8201283453899), powerIntervalFromScaled (519981391526571949/500000000000000000:ℚ) (10592717103977,10593636345845)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (22721150716692,22809281108850), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23675407896100,23771852351622)⟩,⟨powerIntervalFromScaled (132905967711126279/250000000000000000:ℚ) (3946141200395,3951666473366), powerIntervalFromScaled (691409957220069129/1000000000000000000:ℚ) (5809506320918,5814255886658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570)⟩,⟨powerIntervalFromScaled (67710953711276279/250000000000000000:ℚ) (1462626737193,1466863755266), powerIntervalFromScaled (411154627914869129/1000000000000000000:ℚ) (2703535994644,2708862487212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092)⟩,⟨powerIntervalFromScaled (230624728482476279/250000000000000000:ℚ) (8880559480717,8882146092820), powerIntervalFromScaled (1094219520767069129/1000000000000000000:ℚ) (11414669957939,11416946277119)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23675407896100,23771852351622), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24650428824707,24755557287265)⟩,⟨powerIntervalFromScaled (571653678596506661/1000000000000000000:ℚ) (4391097679603,4396539081129), powerIntervalFromScaled (368412456862694931/500000000000000000:ℚ) (6379700536506,6384016798694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562)⟩,⟨powerIntervalFromScaled (293765673079906661/1000000000000000000:ℚ) (1648383064491,1652860799077), powerIntervalFromScaled (219381320727544931/500000000000000000:ℚ) (2974884026176,2980316164608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970)⟩,⟨powerIntervalFromScaled (970795049818406661/1000000000000000000:ℚ) (9573167202688,9573795595533), powerIntervalFromScaled (574035362897944931/500000000000000000:ℚ) (12249629004838,12253375401748)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24650428824707,24755557287265), powerIntervalFromScaled (158799345871/102789888000:ℚ) (25145740566160,25255351288582)⟩,⟨powerIntervalFromScaled (12810132955279183/20000000000000000:ℚ) (5191121674460,5196245609158), powerIntervalFromScaled (731295495435113563/1000000000000000000:ℚ) (6309366780747,6313740779404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22100970423850,22183799184292)⟩,⟨powerIntervalFromScaled (6900329580995183/20000000000000000:ℚ) (2088525406682,2093453107490), powerIntervalFromScaled (424140285006113563/1000000000000000000:ℚ) (2830130548104,2835511193613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076)⟩,⟨powerIntervalFromScaled (20958654799201183/20000000000000000:ℚ) (10712223133876,10713333874221), powerIntervalFromScaled (1146766938884513563/1000000000000000000:ℚ) (12229192349041,12232901713482)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (158799345871/102789888000:ℚ) (25145740566160,25255351288582), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25646260991610,25760448283865)⟩,⟨powerIntervalFromScaled (165188140903381493/250000000000000000:ℚ) (5434399042975,5439388229886), powerIntervalFromScaled (37654452001798409/50000000000000000:ℚ) (6588020958466,6592159420133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22100970423850,22183799184292), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725)⟩,⟨powerIntervalFromScaled (89068887345631493/250000000000000000:ℚ) (2189597704125,2194607803532), powerIntervalFromScaled (21835716426098409/50000000000000000:ℚ) (2954467746477,2959893276683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138)⟩,⟨powerIntervalFromScaled (268081955273406493/250000000000000000:ℚ) (11080666176862,11082379886917), powerIntervalFromScaled (58639553358163409/50000000000000000:ℚ) (12639171502167,12643633518434)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25646260991610,25760448283865), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26151995915279,26270854686202)⟩,⟨powerIntervalFromScaled (34044086457387833/50000000000000000:ℚ) (5679785138794,5684621814856), powerIntervalFromScaled (774770146194959363/1000000000000000000:ℚ) (6869038231383,6872921209433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718)⟩,⟨powerIntervalFromScaled (18364689940087833/50000000000000000:ℚ) (2289978104981,2295063081770), powerIntervalFromScaled (449049184046559363/1000000000000000000:ℚ) (3078092067773,3083554413545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129)⟩,⟨powerIntervalFromScaled (54830532017977833/50000000000000000:ℚ) (11451343053256,11453682052851), powerIntervalFromScaled (1198707670787659363/1000000000000000000:ℚ) (13051723903416,13056963565716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26151995915279,26270854686202), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26662951104234,26786576857251)⟩,⟨powerIntervalFromScaled (175223316646433097/250000000000000000:ℚ) (5927153497638,5931820291714), powerIntervalFromScaled (796337823822493063/1000000000000000000:ℚ) (7152290535467,7155898504853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151)⟩,⟨powerIntervalFromScaled (94517545145833097/250000000000000000:ℚ) (2389539062826,2394691757939), powerIntervalFromScaled (461143676612493063/1000000000000000000:ℚ) (3200873086541,3206364597153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978)⟩,⟨powerIntervalFromScaled (280195071168308097/250000000000000000:ℚ) (11824139252410,11827125387593), powerIntervalFromScaled (1224515721795193063/1000000000000000000:ℚ) (13466731141110,13472772944558)⟩⟩])

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26662951104234,26786576857251), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27179132279195,27307621108127)⟩,⟨powerIntervalFromScaled (90098289683017259/125000000000000000:ℚ) (6176381938107,6180861870560), powerIntervalFromScaled (163558220952420247/200000000000000000:ℚ) (7437653791862,7440967648357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472)⟩,⟨powerIntervalFromScaled (48575458614792259/125000000000000000:ℚ) (2488158683359,2493372296119), powerIntervalFromScaled (94599330979320247/200000000000000000:ℚ) (3322685484027,3328198922207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292)⟩,⟨powerIntervalFromScaled (143104482606942259/125000000000000000:ℚ) (12198943043280,12202597688797), powerIntervalFromScaled (250042842955720247/200000000000000000:ℚ) (13884077521179,13890945464078)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27179132279195,27307621108127), powerIntervalFromScaled (330947614907/205579776000:ℚ) (27439184386673,27570140972113)⟩,⟨powerIntervalFromScaled (756562566419399521/1000000000000000000:ℚ) (6632789173232,6636888121704), powerIntervalFromScaled (32509750764675037/40000000000000000:ℚ) (7370194594581,7373579488081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472), powerIntervalFromScaled (155266812943/102789888000:ℚ) (23974628211751,24073717701406)⟩,⟨powerIntervalFromScaled (414895782665199521/1000000000000000000:ℚ) (2739817132738,2745160039568), powerIntervalFromScaled (18524057681847037/40000000000000000:ℚ) (3220892248728,3226387835153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739)⟩,⟨powerIntervalFromScaled (1184779019400299521/1000000000000000000:ℚ) (12829474947356,12834293191772), powerIntervalFromScaled (49891651527179037/40000000000000000:ℚ) (13836404054837,13843176658623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (330947614907/205579776000:ℚ) (27439184386673,27570140972113), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27700545115321,27833993700253)⟩,⟨powerIntervalFromScaled (766565252635544223/1000000000000000000:ℚ) (6762249205540,6766231344861), powerIntervalFromScaled (20580895736629683/25000000000000000:ℚ) (7510644714522,7513880673215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (23974628211751,24073717701406), powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221)⟩,⟨powerIntervalFromScaled (420109635143344223/1000000000000000000:ℚ) (2790638047184,2796002732317), powerIntervalFromScaled (11717844446549683/25000000000000000:ℚ) (3278502447207,3284008721950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739), powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049)⟩,⟨powerIntervalFromScaled (1196866794002144223/1000000000000000000:ℚ) (13022280540225,13027464042932), powerIntervalFromScaled (31497723838619683/25000000000000000:ℚ) (14042574938432,14049761622494)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27700545115321,27833993700253), powerIntervalFromScaled (111304680759/68526592000:ℚ) (27963215167541,28099180067596)⟩,⟨powerIntervalFromScaled (776537971978610971/1000000000000000000:ℚ) (6892117115687,6895978334012), powerIntervalFromScaled (416849315324292781/500000000000000000:ℚ) (7651546538865,7654629116644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24401945975764,24504843608679)⟩,⟨powerIntervalFromScaled (425262316110110971/1000000000000000000:ℚ) (2841155871305,2846540823925), powerIntervalFromScaled (237132492378442781/500000000000000000:ℚ) (3335806170472,3341321565111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390)⟩,⟨powerIntervalFromScaled (1208925685251410971/1000000000000000000:ℚ) (13215538533628,13221092477174), powerIntervalFromScaled (636249275613992781/500000000000000000:ℚ) (14249255624513,14256862000753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (111304680759/68526592000:ℚ) (27963215167541,28099180067596), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28227195242983,28365700846191)⟩,⟨powerIntervalFromScaled (24577519470093503/31250000000000000:ℚ) (7022379025597,7026115260363), powerIntervalFromScaled (105516507519084419/125000000000000000:ℚ) (7792885895941,7795810698134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24401945975764,24504843608679), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548)⟩,⟨powerIntervalFromScaled (6724276622895189/15625000000000000:ℚ) (2891357184239,2896760937765), powerIntervalFromScaled (59969365986046919/125000000000000000:ℚ) (3392789521251,3398312515604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288)⟩,⟨powerIntervalFromScaled (19077431056713939/15625000000000000:ℚ) (13409235850913,13415165359303), powerIntervalFromScaled (160632495532796919/125000000000000000:ℚ) (14456432637217,14464464256948)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28227195242983,28365700846191), powerIntervalFromScaled (336880469647/205579776000:ℚ) (28492486038568,28633556805107)⟩,⟨powerIntervalFromScaled (796393105479681819/1000000000000000000:ℚ) (7153021261703,7156628499529), powerIntervalFromScaled (170907201326572539/200000000000000000:ℚ) (7934648812907,7937411496186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24833254025441,24940031475616)⟩,⟨powerIntervalFromScaled (435383677857481819/1000000000000000000:ℚ) (2941228836578,2946649968277), powerIntervalFromScaled (97036694736752539/200000000000000000:ℚ) (3449438863691,3454967985424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647)⟩,⟨powerIntervalFromScaled (1232956396708281819/1000000000000000000:ℚ) (13603359559144,13609669698009), powerIntervalFromScaled (259518615377372539/200000000000000000:ℚ) (14664092643300,14672554997395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (336880469647/205579776000:ℚ) (28492486038568,28633556805107), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28759088248510,28902748710461)⟩,⟨powerIntervalFromScaled (161255063995339813/200000000000000000:ℚ) (7284030348761,7287504625343), powerIntervalFromScaled (6757112186665999/7812500000000000:ℚ) (8076821509930,8079417782208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24833254025441,24940031475616), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712)⟩,⟨powerIntervalFromScaled (88070423732799813/200000000000000000:ℚ) (2990757942988,2996195073584), powerIntervalFromScaled (15329702806823371/31250000000000000:ℚ) (3505740816608,3511274640823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771)⟩,⟨powerIntervalFromScaled (248985601825659813/200000000000000000:ℚ) (13797896865843,13804592642614), powerIntervalFromScaled (20470277726941373/15625000000000000:ℚ) (14872222448962,14881120968015)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28759088248510,28902748710461), powerIntervalFromScaled (339846897017/205579776000:ℚ) (29027002564337,29173277325439)⟩,⟨powerIntervalFromScaled (204031792059824377/250000000000000000:ℚ) (7415393003943,7418730403947), powerIntervalFromScaled (875255010865382257/1000000000000000000:ℚ) (8219390394613,8221816014942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25268556320115,25379285668718)⟩,⟨powerIntervalFromScaled (111314726992474377/250000000000000000:ℚ) (3039931875212,3045383668483), powerIntervalFromScaled (495855845193282257/1000000000000000000:ℚ) (3561682247066,3567219395884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33455349392492,33646466654380)⟩,⟨powerIntervalFromScaled (314217580645174377/250000000000000000:ℚ) (13992835115842,13999921479920), powerIntervalFromScaled (1322573943759482257/1000000000000000000:ℚ) (15080808996784,15090149051271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (339846897017/205579776000:ℚ) (29027002564337,29173277325439), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29296229674916,29445143410325)⟩,⟨powerIntervalFromScaled (825948552971992689/1000000000000000000:ℚ) (7547096131227,7550292788171), powerIntervalFromScaled (221392462896899899/250000000000000000:ℚ) (8362342056679,8364592835136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25268556320115,25379285668718), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580)⟩,⟨powerIntervalFromScaled (450103928549792689/1000000000000000000:ℚ) (3088738255472,3094203417830), powerIntervalFromScaled (125274852478274899/250000000000000000:ℚ) (3617250264277,3622789406412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33455349392492,33646466654380), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634)⟩,⟨powerIntervalFromScaled (1268783235787492689/1000000000000000000:ℚ) (14188161788251,14195643631186), powerIntervalFromScaled (333755368079624899/250000000000000000:ℚ) (15289839362768,15299626263205)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29296229674916,29445143410325), powerIntervalFromScaled (114271108129/68526592000:ℚ) (29566770266473,29718347722520)⟩,⟨powerIntervalFromScaled (835739377860425289/1000000000000000000:ℚ) (7679126816022,7682178912159), powerIntervalFromScaled (895854775184813283/1000000000000000000:ℚ) (8505663262884,8507735060460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25707856790545,25822610523331)⟩,⟨powerIntervalFromScaled (454887064248025289/1000000000000000000:ℚ) (3137164950189,3142642230262), powerIntervalFromScaled (506281055265913283/1000000000000000000:ℚ) (3672432213826,3677972064151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152)⟩,⟨powerIntervalFromScaled (1280666648483525289/1000000000000000000:ℚ) (14383864493542,14391746649204), powerIntervalFromScaled (1347440249048013283/1000000000000000000:ℚ) (15499300753487,15509539750594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (114271108129/68526592000:ℚ) (29566770266473,29718347722520), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29838625022615,29992891016566)⟩,⟨powerIntervalFromScaled (422749773776813277/500000000000000000:ℚ) (7811472320041,7814376086233), powerIntervalFromScaled (453054837924519587/500000000000000000:ℚ) (8649340952160,8651229680639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25707856790545,25822610523331), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098)⟩,⟨powerIntervalFromScaled (229804099980413277/500000000000000000:ℚ) (3185200064044,3190688252239), powerIntervalFromScaled (255700326851119587/500000000000000000:ℚ) (3727215672174,3732754991275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028)⟩,⟨powerIntervalFromScaled (646260230699213277/500000000000000000:ℚ) (14579930970725,14588218215483), powerIntervalFromScaled (679915081947619587/500000000000000000:ℚ) (15709180503328,15719876788190)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29838625022615,29992891016566), powerIntervalFromScaled (345779751757/205579776000:ℚ) (30111794624351,30268774044171)⟩,⟨powerIntervalFromScaled (427614483823354629/500000000000000000:ℚ) (7944120076398,7946871791991), powerIntervalFromScaled (916334448820243939/1000000000000000000:ℚ) (8793362230961,8795063852799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26151159339354,26270010344121)⟩,⟨powerIntervalFromScaled (232133610808904629/500000000000000000:ℚ) (3232831934333,3238329862399), powerIntervalFromScaled (516458078815243939/1000000000000000000:ℚ) (3781588441426,3787126035156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853)⟩,⟨powerIntervalFromScaled (652172288119254629/500000000000000000:ℚ) (14776349084614,14785046137515), powerIntervalFromScaled (1372191107888443939/1000000000000000000:ℚ) (15919466071822,15930624776057)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (243/256:ℚ) (8949324106138,8953989351558)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (30111794624351,30268774044171), powerIntervalFromScaled (693042717199/411159552000:ℚ) (30248872704428,30407218192199)⟩,⟨powerIntervalFromScaled (436878518624627949/500000000000000000:ℚ) (8198696010338,8201146633539), powerIntervalFromScaled (456325527082523321/500000000000000000:ℚ) (8741391871711,8743161423199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26151159339354,26270010344121), powerIntervalFromScaled (324176316563/205579776000:ℚ) (26262610755997,26382497514353)⟩,⟨powerIntervalFromScaled (238846754374777949/500000000000000000:ℚ) (3371356576744,3376876882949), powerIntervalFromScaled (255089493190223321/500000000000000000:ℚ) (3714119328106,3719658885078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853), powerIntervalFromScaled (148024725763/82231910400:ℚ) (34771468843333,34976469963064)⟩,⟨powerIntervalFromScaled (662484194127527949/500000000000000000:ℚ) (15120947267400,15130372788220), powerIntervalFromScaled (684788115625773321/500000000000000000:ℚ) (15874907069908,15885967436414)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8949324106138,8953989351558), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (693042717199/411159552000:ℚ) (30248872704428,30407218192199), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30386279750114,30545997554233)⟩,⟨powerIntervalFromScaled (878635352672173587/1000000000000000000:ℚ) (8266150931964,8268519768325), powerIntervalFromScaled (458851712649111939/500000000000000000:ℚ) (8812702772320,8814378996438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324176316563/205579776000:ℚ) (26262610755997,26382497514353), powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764)⟩,⟨powerIntervalFromScaled (480009157829073587/1000000000000000000:ℚ) (3395435809649,3400959121745), powerIntervalFromScaled (256313820125661939/500000000000000000:ℚ) (3740383900807,3745922910919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (34771468843333,34976469963064), powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733)⟩,⟨powerIntervalFromScaled (1330894966562673587/1000000000000000000:ℚ) (15220441441915,15230079508341), powerIntervalFromScaled (687848704024111939/500000000000000000:ℚ) (15979278030954,15990569030867)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (245/256:ℚ) (9106943319365,9110943897556)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30386279750114,30545997554233), powerIntervalFromScaled (696009144569/411159552000:ℚ) (30524015845816,30685112223452)⟩,⟨powerIntervalFromScaled (220876485656976859/250000000000000000:ℚ) (8333675502500,8335961638992), powerIntervalFromScaled (922748190833943707/1000000000000000000:ℚ) (8884091336120,8885673262647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764), powerIntervalFromScaled (108491873479/68526592000:ℚ) (26486264946928,26608236978736)⟩,⟨powerIntervalFromScaled (120577307032401859/250000000000000000:ℚ) (3419407351066,3424933400342), powerIntervalFromScaled (515060666362343707/1000000000000000000:ℚ) (3766539527356,3772077717085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35067585052186,35275742978865)⟩,⟨powerIntervalFromScaled (334203519971701859/250000000000000000:ℚ) (15320018128063,15329869899827), powerIntervalFromScaled (1381811266375243707/1000000000000000000:ℚ) (16083742071521,16095264941541)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9106943319365,9110943897556), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (696009144569/411159552000:ℚ) (30524015845816,30685112223452), powerIntervalFromScaled (348746179127/205579776000:ℚ) (30662081075780,30824562292858)⟩,⟨powerIntervalFromScaled (177673759123017497/200000000000000000:ℚ) (8401268209796,8403470739439), powerIntervalFromScaled (185557067620865663/200000000000000000:ℚ) (8955556013556,8957042678515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108491873479/68526592000:ℚ) (26486264946928,26608236978736), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26598467841453,26721489405533)⟩,⟨powerIntervalFromScaled (96918741145257497/200000000000000000:ℚ) (3443269820547,3448798343363), powerIntervalFromScaled (103495609874365663/200000000000000000:ℚ) (3792584770445,3798121871677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35067585052186,35275742978865), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309)⟩,⟨powerIntervalFromScaled (268545143250417497/200000000000000000:ℚ) (15419675850436,15429742480134), powerIntervalFromScaled (277583558609885663/200000000000000000:ℚ) (16188297673045,16200053642536)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (247/256:ℚ) (9266023223178,9269340043721)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (30662081075780,30824562292858), powerIntervalFromScaled (232991857313/137053184000:ℚ) (30800475524093,30964347855282)⟩,⟨powerIntervalFromScaled (893223900187626551/1000000000000000000:ℚ) (8468927551313,8471045573173), powerIntervalFromScaled (932814854502999881/1000000000000000000:ℚ) (9027095264606,9028485710256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26598467841453,26721489405533), powerIntervalFromScaled (326774924311/205579776000:ℚ) (26710921348665,26834997050304)⟩,⟨powerIntervalFromScaled (486862576754926551/1000000000000000000:ℚ) (3467021850890,3472552588653), powerIntervalFromScaled (519879774005199881/1000000000000000000:ℚ) (3818518205880,3824053955880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309), powerIntervalFromScaled (149211296711/82231910400:ℚ) (35365028179453,35576369059762)⟩,⟨powerIntervalFromScaled (1348629863740326551/1000000000000000000:ℚ) (15519413140886,15529695773990), powerIntervalFromScaled (1394016974950999881/1000000000000000000:ℚ) (16292943324225,16304933615228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9266023223178,9269340043721), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (232991857313/137053184000:ℚ) (30800475524093,30964347855282), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30939199274688,31104469003384)⟩,⟨powerIntervalFromScaled (28064726404827161/31250000000000000:ℚ) (8536652034012,8538684653188), powerIntervalFromScaled (468918363741920059/500000000000000000:ℚ) (9098707558662,9100000833489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (26710921348665,26834997050304), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085)⟩,⟨powerIntervalFromScaled (15284869606614661/31250000000000000:ℚ) (3490662088008,3496194787135), powerIntervalFromScaled (261132912526970059/500000000000000000:ℚ) (3844338422441,3849872563825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (35365028179453,35576369059762), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771)⟩,⟨powerIntervalFromScaled (42328953452827161/31250000000000000:ℚ) (15619228538458,15629728313326), powerIntervalFromScaled (700054399511270059/500000000000000000:ℚ) (16397677520940,16409903348184)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (249/256:ℚ) (9426565362237,9429179197200)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30939199274688,31104469003384), powerIntervalFromScaled (701941999309/411159552000:ℚ) (31078252411339,31244925829652)⟩,⟨powerIntervalFromScaled (2257277046449383/2500000000000000:ℚ) (8604440174234,8606386501851), powerIntervalFromScaled (471425472280275983/500000000000000000:ℚ) (9170391374402,9171586533110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085), powerIntervalFromScaled (65614845637/41115955200:ℚ) (26936580440471,27062778257796)⟩,⟨powerIntervalFromScaled (1228383609882633/2500000000000000:ℚ) (3514189190797,3519723602693), powerIntervalFromScaled (262318093687475983/500000000000000000:ℚ) (3870044021753,3875576302456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771), powerIntervalFromScaled (29960916437/16446382080:ℚ) (35663798859673,35878348906729)⟩,⟨powerIntervalFromScaled (3401039111745383/2500000000000000:ℚ) (15719120589318,15729838637208), powerIntervalFromScaled (703096626134125983/500000000000000000:ℚ) (16502498766180,16514961337090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9426565362237,9429179197200), powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679)⟩ ![
    ⟨⟨powerIntervalFromScaled (701941999309/411159552000:ℚ) (31078252411339,31244925829652), powerIntervalFromScaled (117237535499/68526592000:ℚ) (31217635017665,31385718426405)⟩,⟨powerIntervalFromScaled (907742609781407849/1000000000000000000:ℚ) (8672290497572,8674149650770), powerIntervalFromScaled (947857493306395747/1000000000000000000:ℚ) (9242145199683,9243241303187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (26936580440471,27062778257796), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27049786144459,27177051952245)⟩,⟨powerIntervalFromScaled (493575412694607849/1000000000000000000:ℚ) (3537601830998,3543137712020), powerIntervalFromScaled (526990845890395747/1000000000000000000:ℚ) (3895633618163,3901163791408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (35663798859673,35878348906729), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882)⟩,⟨powerIntervalFromScaled (1366297254614807849/1000000000000000000:ℚ) (15819087846677,15830025291754), powerIntervalFromScaled (1412270321754095747/1000000000000000000:ℚ) (16607405569983,16620106084692)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679), powerIntervalFromScaled (251/256:ℚ) (9588571270355,9590462755148)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (31217635017665,31385718426405), powerIntervalFromScaled (704908426679/411159552000:ℚ) (31357347177129,31526846885792)⟩,⟨powerIntervalFromScaled (228141651832803797/250000000000000000:ℚ) (8740201538759,8741972640683), powerIntervalFromScaled (952856361353638089/1000000000000000000:ℚ) (9313967531425,9314963646840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27049786144459,27177051952245), powerIntervalFromScaled (109791177353/68526592000:ℚ) (27163242699930,27291581128127)⟩,⟨powerIntervalFromScaled (123945430002653797/250000000000000000:ℚ) (3560898693067,3566435804497), powerIntervalFromScaled (529329785587138089/1000000000000000000:ℚ) (3921105838613,3926633662885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882), powerIntervalFromScaled (50132622553/27410636800:ℚ) (35963897725166,36181683218321)⟩,⟨powerIntervalFromScaled (343042832136828797/250000000000000000:ℚ) (15919128870723,15930286830076), powerIntervalFromScaled (1418339994606538089/1000000000000000000:ℚ) (16712396449357,16725336100717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9588571270355,9590462755148), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (704908426679/411159552000:ℚ) (31357347177129,31526846885792), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31497388973040,31668311299793)⟩,⟨powerIntervalFromScaled (458691400027185967/500000000000000000:ℚ) (8808171841552,8809854021349), powerIntervalFromScaled (191569507278527401/200000000000000000:ℚ) (9385856875492,9386752076126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (27163242699930,27291581128127), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022)⟩,⟨powerIntervalFromScaled (248986176167235967/500000000000000000:ℚ) (3584078474064,3589616582079), powerIntervalFromScaled (106330598303107401/200000000000000000:ℚ) (3946459322516,3951984561527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (35963897725166,36181683218321), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992)⟩,⟨powerIntervalFromScaled (689018927429035967/500000000000000000:ℚ) (16019242228564,16030621812212), powerIntervalFromScaled (284880451602507401/200000000000000000:ℚ) (16817469928219,16830649901811)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (253/256:ℚ) (9752042470668,9753192104880)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31497388973040,31668311299793), powerIntervalFromScaled (13879899099/8061952000:ℚ) (31637760488552,31810111760219)⟩,⟨powerIntervalFromScaled (11527389710359841/12500000000000000:ℚ) (8876199958622,8877792351424), powerIntervalFromScaled (240707751542932281/250000000000000000:ℚ) (9457811746589,9458605111936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022), powerIntervalFromScaled (330672835933/205579776000:ℚ) (27390908602970,27521406186398)⟩,⟨powerIntervalFromScaled (6251841201962341/12500000000000000:ℚ) (3607139883513,3612678759153), powerIntervalFromScaled (133490112197407281/250000000000000000:ℚ) (3971692721645,3977215144305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992), powerIntervalFromScaled (150991153133/82231910400:ℚ) (36265325406053,36486372690689)⟩,⟨powerIntervalFromScaled (17298710274544841/12500000000000000:ℚ) (16119426494142,16131028805050), powerIntervalFromScaled (357614274804682281/250000000000000000:ℚ) (16922624537327,16936046011470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9752042470668,9753192104880), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (13879899099/8061952000:ℚ) (31637760488552,31810111760219), powerIntervalFromScaled (354679033867/205579776000:ℚ) (31778461806667,31952248358714)⟩,⟨powerIntervalFromScaled (463495863292435063/500000000000000000:ℚ) (8944284451443,8945786198361), powerIntervalFromScaled (241951689624160077/250000000000000000:ℚ) (9529830668154,9530521283880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (27390908602970,27521406186398), powerIntervalFromScaled (649651937/403097600:ℚ) (27505118069107,27636702199614)⟩,⟨powerIntervalFromScaled (251153269013335063/500000000000000000:ℚ) (3630081643296,3635621062434), powerIntervalFromScaled (134063035646660077/250000000000000000:ℚ) (3996804700013,4002324080401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (36265325406053,36486372690689), powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058)⟩,⟨powerIntervalFromScaled (694874109167485063/500000000000000000:ℚ) (16219680248188,16231506382273), powerIntervalFromScaled (359126126382760077/250000000000000000:ℚ) (17027858814212,17041522959978)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (255/256:ℚ) (9916980475786,9917368624016)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (31778461806667,31952248358714), powerIntervalFromScaled (710841281419/411159552000:ℚ) (31919493010233,32094721186756)⟩,⟨powerIntervalFromScaled (58236527394064981/62500000000000000:ℚ) (9012423890185,9013834138298), powerIntervalFromScaled (486387390615180057/500000000000000000:ℚ) (9601912172257,9602499130195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27505118069107,27636702199614), powerIntervalFromScaled (331972139807/205579776000:ℚ) (27619578623865,27752253955913)⟩,⟨powerIntervalFromScaled (31528129034314981/62500000000000000:ℚ) (3652902487528,3658442230839), powerIntervalFromScaled (269264029073030057/500000000000000000:ℚ) (4021793933761,4027310051093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058), powerIntervalFromScaled (151584438607/82231910400:ℚ) (36568082530272,36792418017599)⟩,⟨powerIntervalFromScaled (87224502031052481/62500000000000000:ℚ) (16320002078141,16332053124288), powerIntervalFromScaled (721272232157330057/500000000000000000:ℚ) (17133171303126,17147079284346)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9916980475786,9917368624016), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (710841281419/411159552000:ℚ) (31919493010233,32094721186756), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (468284650511537231/500000000000000000:ℚ) (9080616853603,9081934755953), powerIntervalFromScaled (488867531145844283/500000000000000000:ℚ) (9674054799481,9674537197621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (27619578623865,27752253955913), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (253288931193137231/500000000000000000:ℚ) (3675601162449,3681141015379), powerIntervalFromScaled (270394090384544283/500000000000000000:ℚ) (4046659111047,4052171749644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (36568082530272,36792418017599), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (700714126513487231/500000000000000000:ℚ) (16420390578086,16432667618159), powerIntervalFromScaled (724288481496094283/500000000000000000:ℚ) (17238560554954,17252713528230)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (1017471559/3212184000:ℚ) (864047404631,874038074064)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (332295980713,337649635380)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (864047404631,874038074064), powerIntervalFromScaled (536919011/1284873600:ℚ) (1558953065093,1572615516737)⟩,⟨powerIntervalFromScaled (89406811875401279/250000000000000000:ℚ) (2201834421478,2206854013380), powerIntervalFromScaled (626890584396342599/1000000000000000000:ℚ) (5029530853966,5034734861405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (332295980713,337649635380), powerIntervalFromScaled (649651937/2141456000:ℚ) (788132923442,797590099201)⟩,⟨powerIntervalFromScaled (108782447313801279/250000000000000000:ℚ) (2938705013719,2944125296734), powerIntervalFromScaled (680065726788142599/1000000000000000000:ℚ) (5669770216676,5674613433986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525), powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176)⟩,⟨powerIntervalFromScaled (102322140464426279/250000000000000000:ℚ) (2685497212292,2690815271572), powerIntervalFromScaled (669241344064242599/1000000000000000000:ℚ) (5537458456248,5542385577505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1558953065093,1572615516737), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (462368610874050969/1000000000000000000:ℚ) (3213393987462,3218888069273), powerIntervalFromScaled (178541261615892783/250000000000000000:ℚ) (6093062902591,6097607017871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (788132923442,797590099201), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (564568818573050969/1000000000000000000:ℚ) (4311240126554,4316701785328), powerIntervalFromScaled (197811765157167783/250000000000000000:ℚ) (7085102273755,7088777027039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (517015234009950969/1000000000000000000:ℚ) (3787593877770,3793131208485), powerIntervalFromScaled (191393501849917783/250000000000000000:ℚ) (6749384217454,6753378132513)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2737177577194,2753878298688)⟩,⟨powerIntervalFromScaled (148220141799426071/250000000000000000:ℚ) (4633149134681,4638515948026), powerIntervalFromScaled (40987663392058849/62500000000000000:ℚ) (5374590512296,5379614373519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (649651937/1511616000:ℚ) (1655006175122,1669041848227)⟩,⟨powerIntervalFromScaled (175341053060951071/250000000000000000:ℚ) (5933015589598,5937678166926), powerIntervalFromScaled (47356109693533849/62500000000000000:ℚ) (6647440999098,6651526916800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055)⟩,⟨powerIntervalFromScaled (161822176015251071/250000000000000000:ℚ) (5272217574044,5277298457381), powerIntervalFromScaled (44394846234833849/62500000000000000:ℚ) (6044814549786,6049395050266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2737177577194,2753878298688), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3015099188139,3032118688217)⟩,⟨powerIntervalFromScaled (37389367061035897/62500000000000000:ℚ) (4694801102360,4700145837457), powerIntervalFromScaled (660119034697318553/1000000000000000000:ℚ) (5426732499407,5431726186579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1511616000:ℚ) (1655006175122,1669041848227), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519)⟩,⟨powerIntervalFromScaled (44564774690398397/62500000000000000:ℚ) (6078896692277,6083451550401), powerIntervalFromScaled (768336174904518553/1000000000000000000:ℚ) (6785252855121,6789213846787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055), powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022)⟩,⟨powerIntervalFromScaled (40749668556004647/62500000000000000:ℚ) (5328725372505,5333775146764), powerIntervalFromScaled (714425139894618553/1000000000000000000:ℚ) (6096328950022,6100870581488)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3015099188139,3032118688217), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3307317997281,3324542855012)⟩,⟨powerIntervalFromScaled (59977332175439091/100000000000000000:ℚ) (4712638197251,4717976316837), powerIntervalFromScaled (660633728870063913/1000000000000000000:ℚ) (5432960720019,5437950752466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723)⟩,⟨powerIntervalFromScaled (72094042728329091/100000000000000000:ℚ) (6178325500794,6182803915810), powerIntervalFromScaled (775215866108063913/1000000000000000000:ℚ) (6874854744904,6878732249877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126)⟩,⟨powerIntervalFromScaled (65248521364299091/100000000000000000:ℚ) (5334626417015,5339672890455), powerIntervalFromScaled (714325034832963913/1000000000000000000:ℚ) (6095071843492,6099614431293)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3307317997281,3324542855012), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3458814271993,3476097130342)⟩,⟨powerIntervalFromScaled (122607195763591407/200000000000000000:ℚ) (4866799938892,4872076690734), powerIntervalFromScaled (644679695731771391/1000000000000000000:ℚ) (5240972888986,5246070582931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2216752149272,2232486743539)⟩,⟨powerIntervalFromScaled (147479403499651407/200000000000000000:ℚ) (6386991905009,6391302114850), powerIntervalFromScaled (765667959133871391/1000000000000000000:ℚ) (6750603243754,6754596044579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2938848565129,2955793084219)⟩,⟨powerIntervalFromScaled (133013276686051407/200000000000000000:ℚ) (5486694123774,5491652180781), powerIntervalFromScaled (697345004815371391/1000000000000000000:ℚ) (5883046310894,5887744552187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3458814271993,3476097130342), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3613914974787,3631224931947)⟩,⟨powerIntervalFromScaled (610850824370669759/1000000000000000000:ℚ) (4841290969303,4846578389082), powerIntervalFromScaled (128442298854079081/200000000000000000:ℚ) (5211469312563,5216582623215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2216752149272,2232486743539), powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662)⟩,⟨powerIntervalFromScaled (738414642199169759/1000000000000000000:ℚ) (6399967959416,6404267367277), powerIntervalFromScaled (153283541308499081/200000000000000000:ℚ) (6760333764567,6764317659486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2938848565129,2955793084219), powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872)⟩,⟨powerIntervalFromScaled (662095674578169759/1000000000000000000:ℚ) (5450663942199,5455643527784), powerIntervalFromScaled (138841612991359081/200000000000000000:ℚ) (5844140172667,5848865740334)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3613914974787,3631224931947), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3772629769170,3789935102608)⟩,⟨powerIntervalFromScaled (607723465417283611/1000000000000000000:ℚ) (4804857771086,4810160076512), powerIntervalFromScaled (127759906559601793/200000000000000000:ℚ) (5170772543882,5175906983438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2465920891790,2482182435299)⟩,⟨powerIntervalFromScaled (738498732148183611/1000000000000000000:ℚ) (6401040594471,6405339107641), powerIntervalFromScaled (153246669983681793/200000000000000000:ℚ) (6757940694315,6761926781456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3269182834418,3286388014289)⟩,⟨powerIntervalFromScaled (658078174249183611/1000000000000000000:ℚ) (5402058972086,5407067031940), powerIntervalFromScaled (138004550786501793/200000000000000000:ℚ) (5792360557980,5797121889371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3772629769170,3789935102608), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3934968148748,3952236327862)⟩,⟨powerIntervalFromScaled (603655887752131331/1000000000000000000:ℚ) (4757603376822,4762924369687), powerIntervalFromScaled (634446064244607863/1000000000000000000:ℚ) (5118994512811,5124155137573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2465920891790,2482182435299), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812)⟩,⟨powerIntervalFromScaled (737651104257131331/1000000000000000000:ℚ) (6390231054904,6394538572008), powerIntervalFromScaled (765116951982607863/1000000000000000000:ℚ) (6743454917733,6747454247665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3269182834418,3286388014289), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035)⟩,⟨powerIntervalFromScaled (653015363234831331/1000000000000000000:ℚ) (5341006608382,5346049501940), powerIntervalFromScaled (684790757719807863/1000000000000000000:ℚ) (5727839727682,5732644648299)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3934968148748,3952236327862), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4100939443525,4118137141865)⟩,⟨powerIntervalFromScaled (598650199013733143/1000000000000000000:ℚ) (4699656514288,4704999458668), powerIntervalFromScaled (39322092672944113/62500000000000000:ℚ) (5056272544383,5061463833128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194)⟩,⟨powerIntervalFromScaled (735873704180833143/1000000000000000000:ℚ) (6367583437857,6371909730367), powerIntervalFromScaled (47691920286556613/62500000000000000:ℚ) (6716930056915,6720953514349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3618240291378,3635550549909)⟩,⟨powerIntervalFromScaled (646908858209333143/1000000000000000000:ℚ) (5267664955119,5272748305277), powerIntervalFromScaled (42407119970812863/62500000000000000:ℚ) (5650740286317,5655595859692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4100939443525,4118137141865), powerIntervalFromScaled (574496653/856582400:ℚ) (4270552825841,4287645932914)⟩,⟨powerIntervalFromScaled (118541727407592937/200000000000000000:ℚ) (4631171936701,4636539437767), powerIntervalFromScaled (973319271734139/1562500000000000:ℚ) (4982769686570,4987995419619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838)⟩,⟨powerIntervalFromScaled (146633722849112937/200000000000000000:ℚ) (6333164705853,6337519300267), powerIntervalFromScaled (2375303244907653/3125000000000000:ℚ) (6678442505079,6682500691314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3618240291378,3635550549909), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876)⟩,⟨powerIntervalFromScaled (127952083868352937/200000000000000000:ℚ) (5182223340303,5187351883388), powerIntervalFromScaled (4194964057028431/6250000000000000:ℚ) (5561255675928,5566168053846)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4270552825841,4287645932914), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4443817315993,4460770948675)⟩,⟨powerIntervalFromScaled (585833579431691117/1000000000000000000:ℚ) (4552330859467,4557724742924), powerIntervalFromScaled (307880663154927073/500000000000000000:ℚ) (4898675138487,4903938277482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650)⟩,⟨powerIntervalFromScaled (729538062634191117/1000000000000000000:ℚ) (6287064770508,6291456831183), powerIntervalFromScaled (378099217015577073/500000000000000000:ℚ) (6628091529453,6632194645533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876), powerIntervalFromScaled (889928211/1370531840:ℚ) (3986137261422,4003387151136)⟩,⟨powerIntervalFromScaled (631571959185591117/1000000000000000000:ℚ) (5084902966487,5090080402477), powerIntervalFromScaled (331416966847027073/500000000000000000:ℚ) (5459610796821,5464585069861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4443817315993,4460770948675), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4620741787552,4637520301125)⟩,⟨powerIntervalFromScaled (289013777296422933/500000000000000000:ℚ) (4463341511421,4468762703603), powerIntervalFromScaled (607667345241997991/1000000000000000000:ℚ) (4804204786659,4809507355096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579)⟩,⟨powerIntervalFromScaled (362492217023722933/500000000000000000:ℚ) (6229396648851,6233834861472), powerIntervalFromScaled (751377635434097991/1000000000000000000:ℚ) (6565999445728,6570157176328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1370531840:ℚ) (3986137261422,4003387151136), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4177185642013,4194340316415)⟩,⟨powerIntervalFromScaled (311172776531922933/500000000000000000:ℚ) (4975957709064,4981186552080), powerIntervalFromScaled (653435350699097991/1000000000000000000:ℚ) (5346062766437,5351102814879)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4620741787552,4637520301125), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405)⟩,⟨powerIntervalFromScaled (55089107023895097/100000000000000000:ℚ) (4158406368917,4163900555740), powerIntervalFromScaled (606758302753734071/1000000000000000000:ℚ) (4793631616215,4798938424753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579), powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227)⟩,⟨powerIntervalFromScaled (70437586485675097/100000000000000000:ℚ) (5970546989775,5975182363825), powerIntervalFromScaled (753750399372734071/1000000000000000000:ℚ) (6596537333843,6600668313944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4177185642013,4194340316415), powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356)⟩,⟨powerIntervalFromScaled (59204561404385097/100000000000000000:ℚ) (4623549701329,4628919841719), powerIntervalFromScaled (651113917307634071/1000000000000000000:ℚ) (5318134619859,5323190293528)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5759627875250,5774565790975)⟩,⟨powerIntervalFromScaled (122638570517802167/250000000000000000:ℚ) (3505780701912,3511314528973), powerIntervalFromScaled (597237403270691743/1000000000000000000:ℚ) (4683342937087,4688691868097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356)⟩,⟨powerIntervalFromScaled (164295957683277167/250000000000000000:ℚ) (5391257929664,5396272227989), powerIntervalFromScaled (750818392267791743/1000000000000000000:ℚ) (6558808504427,6562972503104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356), powerIntervalFromScaled (3856355581/5139494400:ℚ) (5423713207119,5439314248500)⟩,⟨powerIntervalFromScaled (131019859079677167/250000000000000000:ℚ) (3864001354044,3869534095301), powerIntervalFromScaled (638442950505291743/1000000000000000000:ℚ) (5166525251438,5171661868402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5759627875250,5774565790975), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6593142113281,6606048657706)⟩,⟨powerIntervalFromScaled (86930945043246319/200000000000000000:ℚ) (2933984424577,2939403111441), powerIntervalFromScaled (538280749605174469/1000000000000000000:ℚ) (4019076103794,4024592587365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044)⟩,⟨powerIntervalFromScaled (122908283896486319/200000000000000000:ℚ) (4884399071283,4889668345810), powerIntervalFromScaled (705136785201074469/1000000000000000000:ℚ) (5980041623121,5984670059017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/5139494400:ℚ) (5423713207119,5439314248500), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6351116696335,6364666894006)⟩,⟨powerIntervalFromScaled (91758580317246319/200000000000000000:ℚ) (3176888122786,3182374501924), powerIntervalFromScaled (571872216418274469/1000000000000000000:ℚ) (4393568405638,4399009145371)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6593142113281,6606048657706), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (234187894336062769/500000000000000000:ℚ) (3275023759366,3280529432207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (324314937887862769/500000000000000000:ℚ) (5288302183293,5293374303928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6351116696335,6364666894006), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (246289165183362769/500000000000000000:ℚ) (3527089521350,3532624771669)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114)⟩,⟨powerIntervalFromScaled (518081680443/5000000000000:ℚ) (355637530458,357427500799), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (643242484630934071/1000000000000000000:ℚ) (5223786734146,5228893555457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90788076042648929/250000000000000000:ℚ) (2252078491997,2257135992740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (815375261469434071/1000000000000000000:ℚ) (7405340721745,7408688720364)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (1041916289/755808000:ℚ) (19750279574328,19813785681524)⟩,⟨powerIntervalFromScaled (2843069543531977/7812500000000000:ℚ) (2259023658878,2264086266054), powerIntervalFromScaled (149014730281317783/250000000000000000:ℚ) (4669748899345,4675102753711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (649651937/513949440:ℚ) (16433570105277,16472121053357)⟩,⟨powerIntervalFromScaled (725357170454579/15625000000000000:ℚ) (109101777738,109846041158), powerIntervalFromScaled (65473114577142783/250000000000000000:ℚ) (1392043175749,1396179633404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597)⟩,⟨powerIntervalFromScaled (4177466075063227/7812500000000000:ℚ) (3979962562390,3985484009482), powerIntervalFromScaled (199615981858142783/250000000000000000:ℚ) (7180411111631,7183990847512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19750279574328,19813785681524), powerIntervalFromScaled (122414859/85658240:ℚ) (21317573966191,21393824480622)⟩,⟨powerIntervalFromScaled (430991028040250969/1000000000000000000:ℚ) (2897661049889,2903067071080), powerIntervalFromScaled (680598904980997619/1000000000000000000:ℚ) (5676313352979,5681152299648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16433570105277,16472121053357), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180)⟩,⟨powerIntervalFromScaled (99320081135150969/1000000000000000000:ℚ) (334149904942,335863220968), powerIntervalFromScaled (331948224036797619/1000000000000000000:ℚ) (1973150159555,1977974772749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988)⟩,⟨powerIntervalFromScaled (631753498335150969/1000000000000000000:ℚ) (5087054154153,5092230539486), powerIntervalFromScaled (915270536917597619/1000000000000000000:ℚ) (8778340970181,8780062273623)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21317573966191,21393824480622), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22124963450131,22207995791005)⟩,⟨powerIntervalFromScaled (271174765137884469/500000000000000000:ℚ) (4063865263630,4069375360363), powerIntervalFromScaled (678714903959942599/1000000000000000000:ℚ) (5653203817503,5658057796740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18594322376175,18648805448892)⟩,⟨powerIntervalFromScaled (98216179712784469/500000000000000000:ℚ) (911639122576,914930627829), powerIntervalFromScaled (322795869748642599/1000000000000000000:ℚ) (1893608606462,1898356265338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745)⟩,⟨powerIntervalFromScaled (387514551243784469/500000000000000000:ℚ) (6872417342626,6876297141985), powerIntervalFromScaled (930271792533942599/1000000000000000000:ℚ) (8990900247770,8992339482126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22124963450131,22207995791005), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22948225789312,23038317600245)⟩,⟨powerIntervalFromScaled (14380791093058221/25000000000000000:ℚ) (4431605124416,4437035412813), powerIntervalFromScaled (716364621332710783/1000000000000000000:ℚ) (6120701101515,6125224115106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18594322376175,18648805448892), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369)⟩,⟨powerIntervalFromScaled (5554188408168221/25000000000000000:ℚ) (1092725480743,1096371848383), powerIntervalFromScaled (353160107045110783/1000000000000000000:ℚ) (2161477480440,2166465374695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305)⟩,⟨powerIntervalFromScaled (20615186322563221/25000000000000000:ℚ) (7529068427560,7532284555046), powerIntervalFromScaled (985310155538710783/1000000000000000000:ℚ) (9784560794196,9784881465241)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22948225789312,23038317600245), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23787393843675,23884826132392)⟩,⟨powerIntervalFromScaled (303600612086424663/500000000000000000:ℚ) (4798782349933,4804087097277), powerIntervalFromScaled (376561841173171949/500000000000000000:ℚ) (6588466962656,6592605032922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967)⟩,⟨powerIntervalFromScaled (123487318139324663/500000000000000000:ℚ) (1276931545812,1280892299780), powerIntervalFromScaled (191308413301921949/500000000000000000:ℚ) (2431950114786,2437129743954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460)⟩,⟨powerIntervalFromScaled (436883478502124663/500000000000000000:ℚ) (8198832995945,8201283453899), powerIntervalFromScaled (519981391526571949/500000000000000000:ℚ) (10592717103977,10593636345845)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23787393843675,23884826132392), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24642499982721,24747557076943)⟩,⟨powerIntervalFromScaled (159562045885701279/250000000000000000:ℚ) (5164205832309,5169343636125), powerIntervalFromScaled (788980429752169129/1000000000000000000:ℚ) (7055252579856,7058956696439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570)⟩,⟨powerIntervalFromScaled (67710953711276279/250000000000000000:ℚ) (1462626737193,1466863755266), powerIntervalFromScaled (411154627914869129/1000000000000000000:ℚ) (2703535994644,2708862487212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092)⟩,⟨powerIntervalFromScaled (230624728482476279/250000000000000000:ℚ) (8880559480717,8882146092820), powerIntervalFromScaled (1094219520767069129/1000000000000000000:ℚ) (11414669957939,11416946277119)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24642499982721,24747557076943), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25076039819166,25185016964792)⟩,⟨powerIntervalFromScaled (696377386297635179/1000000000000000000:ℚ) (5871036524242,5875743242209), powerIntervalFromScaled (389885440739044931/500000000000000000:ℚ) (6934386716107,6938207779929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21294047672821,21370102728149)⟩,⟨powerIntervalFromScaled (321780172118935179/1000000000000000000:ℚ) (1884846211458,1889585088973), powerIntervalFromScaled (199139728906894931/500000000000000000:ℚ) (2579866881867,2585131855783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28193134417715,28331311536070)⟩,⟨powerIntervalFromScaled (998809548857435179/1000000000000000000:ℚ) (9982485073017,9982511405635), powerIntervalFromScaled (547200169302944931/500000000000000000:ℚ) (11417441884721,11419722935377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25076039819166,25185016964792), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25513576100894,25626545605522)⟩,⟨powerIntervalFromScaled (711716870903106661/1000000000000000000:ℚ) (6062348159837,6066915504553), powerIntervalFromScaled (796489357151023367/1000000000000000000:ℚ) (7154293596533,7157899560304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21294047672821,21370102728149), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562)⟩,⟨powerIntervalFromScaled (333517656268606661/1000000000000000000:ℚ) (1986894841347,1991732257221), powerIntervalFromScaled (411328253055023367/1000000000000000000:ℚ) (2705216351661,2710543620567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28193134417715,28331311536070), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970)⟩,⟨powerIntervalFromScaled (1023426330758006661/1000000000000000000:ℚ) (10346131365165,10346661931801), powerIntervalFromScaled (1120636337395823367/1000000000000000000:ℚ) (11821907715122,11824889923231)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25513576100894,25626545605522), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25955112742886,26072147317274)⟩,⟨powerIntervalFromScaled (14536427507653183/20000000000000000:ℚ) (6252639567285,6257059274686), powerIntervalFromScaled (812975098304313563/1000000000000000000:ℚ) (7373282070811,7376663733289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22100970423850,22183799184292)⟩,⟨powerIntervalFromScaled (6900329580995183/20000000000000000:ℚ) (2088525406682,2093453107490), powerIntervalFromScaled (424140285006113563/1000000000000000000:ℚ) (2830130548104,2835511193613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076)⟩,⟨powerIntervalFromScaled (20958654799201183/20000000000000000:ℚ) (10712223133876,10713333874221), powerIntervalFromScaled (1146766938884513563/1000000000000000000:ℚ) (12229192349041,12232901713482)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25955112742886,26072147317274), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26400653632227,26521826387767)⟩,⟨powerIntervalFromScaled (185422445321531493/250000000000000000:ℚ) (6441787542149,6446051868333), powerIntervalFromScaled (41461342521308409/50000000000000000:ℚ) (7591222689067,7594371414999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22100970423850,22183799184292), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725)⟩,⟨powerIntervalFromScaled (89068887345631493/250000000000000000:ℚ) (2189597704125,2194607803532), powerIntervalFromScaled (21835716426098409/50000000000000000:ℚ) (2954467746477,2959893276683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138)⟩,⟨powerIntervalFromScaled (268081955273406493/250000000000000000:ℚ) (11080666176862,11082379886917), powerIntervalFromScaled (58639553358163409/50000000000000000:ℚ) (12639171502167,12643633518434)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26400653632227,26521826387767), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26850202628523,26975587074756)⟩,⟨powerIntervalFromScaled (37816049660472833/50000000000000000:ℚ) (6629672536832,6633774250849), powerIntervalFromScaled (845243385050359363/1000000000000000000:ℚ) (7807989566241,7810897279258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718)⟩,⟨powerIntervalFromScaled (18364689940087833/50000000000000000:ℚ) (2289978104981,2295063081770), powerIntervalFromScaled (449049184046559363/1000000000000000000:ℚ) (3078092067773,3083554413545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129)⟩,⟨powerIntervalFromScaled (54830532017977833/50000000000000000:ℚ) (11451343053256,11453682052851), powerIntervalFromScaled (1198707670787659363/1000000000000000000:ℚ) (13051723903416,13056963565716)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26850202628523,26975587074756), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27076481365495,27203999346902)⟩,⟨powerIntervalFromScaled (786074890365762743/1000000000000000000:ℚ) (7017048106274,7020789527694), powerIntervalFromScaled (838080072787593063/1000000000000000000:ℚ) (7710799958917,7713816866348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23131947557816,23223634141137)⟩,⟨powerIntervalFromScaled (393431133038962743/1000000000000000000:ℚ) (2533780939974,2539020728141), powerIntervalFromScaled (440043552211093063/1000000000000000000:ℚ) (2987674209570,2993110380315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30626497923805,30788621946378)⟩,⟨powerIntervalFromScaled (1136141237128862743/1000000000000000000:ℚ) (12063043337263,12066453550795), powerIntervalFromScaled (1196542332735193063/1000000000000000000:ℚ) (13017093242397,13022266861379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27076481365495,27203999346902), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27303763564317,27433433606478)⟩,⟨powerIntervalFromScaled (198335452901833097/250000000000000000:ℚ) (7112724336435,7116371749323), powerIntervalFromScaled (845778851181292283/1000000000000000000:ℚ) (7815270264953,7818169724470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23131947557816,23223634141137), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151)⟩,⟨powerIntervalFromScaled (99722107709858097/250000000000000000:ℚ) (2585674294999,2590942354241), powerIntervalFromScaled (445899029048592283/1000000000000000000:ℚ) (3046365849010,3051819471768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30626497923805,30788621946378), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978)⟩,⟨powerIntervalFromScaled (287085866859583097/250000000000000000:ℚ) (12253905566079,12257659718895), powerIntervalFromScaled (1209271074231292283/1000000000000000000:ℚ) (13221087187000,13226651829635)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27303763564317,27433433606478), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27532049699895,27663890377474)⟩,⟨powerIntervalFromScaled (200137237599854989/250000000000000000:ℚ) (7208022665657,7211574518014), powerIntervalFromScaled (170683606339360247/200000000000000000:ℚ) (7919376173894,7922156507027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23551296745046,23646649355652)⟩,⟨powerIntervalFromScaled (101071263961329989/250000000000000000:ℚ) (2637321120865,2642615759878), powerIntervalFromScaled (90338785902920247/200000000000000000:ℚ) (3104809365632,3110278675252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31181712610331,31349432344876)⟩,⟨powerIntervalFromScaled (290129311945629989/250000000000000000:ℚ) (12445274008799,12449377519305), powerIntervalFromScaled (244394445687400247/200000000000000000:ℚ) (13425646331562,13431607853658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27532049699895,27663890377474), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27761340245490,27895370182088)⟩,⟨powerIntervalFromScaled (100962022128779759/125000000000000000:ℚ) (7302929308984,7306384111145), powerIntervalFromScaled (172199494141464201/200000000000000000:ℚ) (8023103283874,8025762878243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23551296745046,23646649355652), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472)⟩,⟨powerIntervalFromScaled (51202610193167259/125000000000000000:ℚ) (2688706828084,2694026401193), powerIntervalFromScaled (91485622689144201/200000000000000000:ℚ) (3162989740883,3168473021936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31181712610331,31349432344876), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292)⟩,⟨powerIntervalFromScaled (146582808509229759/125000000000000000:ℚ) (12637134978761,12641593206150), powerIntervalFromScaled (246929134665544201/200000000000000000:ℚ) (13630756595509,13637120791673)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27761340245490,27895370182088), powerIntervalFromScaled (167037040847/102789888000:ℚ) (27991635672739,28127873540740)⟩,⟨powerIntervalFromScaled (814783363048899521/1000000000000000000:ℚ) (7397430674851,7400786999003), powerIntervalFromScaled (34740681039183037/40000000000000000:ℚ) (8126437385098,8128974693950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472), powerIntervalFromScaled (155266812943/102789888000:ℚ) (23974628211751,24073717701406)⟩,⟨powerIntervalFromScaled (414895782665199521/1000000000000000000:ℚ) (2739817132738,2745160039568), powerIntervalFromScaled (18524057681847037/40000000000000000:ℚ) (3220892248728,3226387835153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739)⟩,⟨powerIntervalFromScaled (1184779019400299521/1000000000000000000:ℚ) (12829474947356,12834293191772), powerIntervalFromScaled (49891651527179037/40000000000000000:ℚ) (13836404054837,13843176658623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (27991635672739,28127873540740), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28222936451655,28361400972085)⟩,⟨powerIntervalFromScaled (821810381242144223/1000000000000000000:ℚ) (7491513361377,7494769841080), powerIntervalFromScaled (21899413916209683/25000000000000000:ℚ) (8229364456259,8231777997989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (23974628211751,24073717701406), powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221)⟩,⟨powerIntervalFromScaled (420109635143344223/1000000000000000000:ℚ) (2790638047184,2796002732317), powerIntervalFromScaled (11717844446549683/25000000000000000:ℚ) (3278502447207,3284008721950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739), powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049)⟩,⟨powerIntervalFromScaled (1196866794002144223/1000000000000000000:ℚ) (13022280540225,13027464042932), powerIntervalFromScaled (31497723838619683/25000000000000000:ℚ) (14042574938432,14049761622494)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28222936451655,28361400972085), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28455243050649,28595952993027)⟩,⟨powerIntervalFromScaled (828777105612010971/1000000000000000000:ℚ) (7585164152819,7588319482519), powerIntervalFromScaled (441687961595842781/500000000000000000:ℚ) (8331870661084,8334159018758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24401945975764,24504843608679)⟩,⟨powerIntervalFromScaled (425262316110110971/1000000000000000000:ℚ) (2841155871305,2846540823925), powerIntervalFromScaled (237132492378442781/500000000000000000:ℚ) (3335806170472,3341321565111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390)⟩,⟨powerIntervalFromScaled (1208925685251410971/1000000000000000000:ℚ) (13215538533628,13221092477174), powerIntervalFromScaled (636249275613992781/500000000000000000:ℚ) (14249255624513,14256862000753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28455243050649,28595952993027), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28688555936536,28831530118730)⟩,⟨powerIntervalFromScaled (26115106604806003/31250000000000000:ℚ) (7678370016154,7681422950693), powerIntervalFromScaled (111339373425821919/125000000000000000:ℚ) (8433942345015,8436104165891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24401945975764,24504843608679), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548)⟩,⟨powerIntervalFromScaled (6724276622895189/15625000000000000:ℚ) (2891357184239,2896760937765), powerIntervalFromScaled (59969365986046919/125000000000000000:ℚ) (3392789521251,3398312515604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288)⟩,⟨powerIntervalFromScaled (19077431056713939/15625000000000000:ℚ) (13409235850913,13415165359303), powerIntervalFromScaled (160632495532796919/125000000000000000:ℚ) (14456432637217,14464464256948)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28688555936536,28831530118730), powerIntervalFromScaled (33927129719/20557977600:ℚ) (28922875574551,29068132862632)⟩,⟨powerIntervalFromScaled (842529174834981819/1000000000000000000:ℚ) (7771118097797,7774067451925), powerIntervalFromScaled (179598722477072539/200000000000000000:ℚ) (8535566032011,8537600027057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24833254025441,24940031475616)⟩,⟨powerIntervalFromScaled (435383677857481819/1000000000000000000:ℚ) (2941228836578,2946649968277), powerIntervalFromScaled (97036694736752539/200000000000000000:ℚ) (3449438863691,3454967985424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647)⟩,⟨powerIntervalFromScaled (1232956396708281819/1000000000000000000:ℚ) (13603359559144,13609669698009), powerIntervalFromScaled (259518615377372539/200000000000000000:ℚ) (14664092643300,14672554997395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (28922875574551,29068132862632), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29158202428354,29305761736455)⟩,⟨powerIntervalFromScaled (169862854714999813/200000000000000000:ℚ) (7863395720451,7866240368331), powerIntervalFromScaled (14143932226447623/15625000000000000:ℚ) (8636728421472,8638633364881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24833254025441,24940031475616), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712)⟩,⟨powerIntervalFromScaled (88070423732799813/200000000000000000:ℚ) (2990757942988,2996195073584), powerIntervalFromScaled (15329702806823371/31250000000000000:ℚ) (3505740816608,3511274640823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771)⟩,⟨powerIntervalFromScaled (248985601825659813/200000000000000000:ℚ) (13797896865843,13804592642614), powerIntervalFromScaled (20470277726941373/15625000000000000:ℚ) (14872222448962,14881120968015)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (233/256:ℚ) (8183083555420,8190790654831)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29158202428354,29305761736455), powerIntervalFromScaled (341220253001/205579776000:ℚ) (29276243705644,29424961131534)⟩,⟨powerIntervalFromScaled (864462971480762961/1000000000000000000:ℚ) (8070673708092,8073277254568), powerIntervalFromScaled (900423391474882257/1000000000000000000:ℚ) (8569577198731,8571568006148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712), powerIntervalFromScaled (105893265731/68526592000:ℚ) (25159356070530,25269090664747)⟩,⟨powerIntervalFromScaled (453683293226962961/1000000000000000000:ℚ) (3124954684400,3130429015892), powerIntervalFromScaled (484836344796182257/1000000000000000000:ℚ) (3445807425607,3451336196797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771), powerIntervalFromScaled (48352766131/27410636800:ℚ) (33310769209227,33500376154632)⟩,⟨powerIntervalFromScaled (1265294707837762961/1000000000000000000:ℚ) (14130873597053,14138239024963), powerIntervalFromScaled (1307964893784682257/1000000000000000000:ℚ) (14836656252939,14845479924757)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8183083555420,8190790654831), powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868)⟩ ![
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (29276243705644,29424961131534), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29394536960047,29544417250220)⟩,⟨powerIntervalFromScaled (216960678488174377/250000000000000000:ℚ) (8117153666819,8119702043136), powerIntervalFromScaled (45197678778042101/50000000000000000:ℚ) (8619068608819,8620996209526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105893265731/68526592000:ℚ) (25159356070530,25269090664747), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25268556320115,25379285668718)⟩,⟨powerIntervalFromScaled (114038487610324377/250000000000000000:ℚ) (3150031886104,3155512195935), powerIntervalFromScaled (24372020870532101/50000000000000000:ℚ) (3473079422252,3478610685644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (33310769209227,33500376154632), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33455349392492,33646466654380)⟩,⟨powerIntervalFromScaled (317823816077749377/250000000000000000:ℚ) (14229459855348,14237025836611), powerIntervalFromScaled (65707925798842101/50000000000000000:ℚ) (14940011248195,14949052780770)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868), powerIntervalFromScaled (235/256:ℚ) (8333422876976,8340558667877)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29394536960047,29544417250220), powerIntervalFromScaled (913385485/548212736:ℚ) (29513082249086,29664130156000)⟩,⟨powerIntervalFromScaled (871207235586878587/1000000000000000000:ℚ) (8163509186397,8166002141847), powerIntervalFromScaled (226867131538774899/250000000000000000:ℚ) (8668437116231,8670301241697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25268556320115,25379285668718), powerIntervalFromScaled (318979101067/205579776000:ℚ) (25378006455822,25489735089183)⟩,⟨powerIntervalFromScaled (458609171593678587/1000000000000000000:ℚ) (3175015962630,3180501929788), powerIntervalFromScaled (122507254868349899/250000000000000000:ℚ) (3500257598488,3505791024891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33455349392492,33646466654380), powerIntervalFromScaled (145651583867/82231910400:ℚ) (33600260422815,33792894445578)⟩,⟨powerIntervalFromScaled (1277288478831378587/1000000000000000000:ℚ) (14328143795739,14335911562060), powerIntervalFromScaled (330086238778224899/250000000000000000:ℚ) (15043474924259,15052735628201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8333422876976,8340558667877), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (29513082249086,29664130156000), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29631879630184,29784099912257)⟩,⟨powerIntervalFromScaled (874556521446892689/1000000000000000000:ℚ) (8209738739243,8212176030419), powerIntervalFromScaled (56935514175749591/62500000000000000:ℚ) (8717681129028,8719481518377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318979101067/205579776000:ℚ) (25378006455822,25489735089183), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580)⟩,⟨powerIntervalFromScaled (461048942120492689/1000000000000000000:ℚ) (3199905392610,3205396701439), powerIntervalFromScaled (30787633434018341/62500000000000000:ℚ) (3527340377841,3532875643759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (33600260422815,33792894445578), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634)⟩,⟨powerIntervalFromScaled (1283274338819792689/1000000000000000000:ℚ) (14426923865902,14434894641739), powerIntervalFromScaled (82907762334355841/62500000000000000:ℚ) (15147045685803,15156526864284)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (237/256:ℚ) (8485214997215,8491761089968)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29631879630184,29784099912257), powerIntervalFromScaled (343818860749/205579776000:ℚ) (29750929160671,29904326582273)⟩,⟨powerIntervalFromScaled (54868159791487413/62500000000000000:ℚ) (8255840808079,8258222198850), powerIntervalFromScaled (914452661160113283/1000000000000000000:ℚ) (8766799065603,8768535465585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580), powerIntervalFromScaled (18839906173/12092928000:ℚ) (25597656630059,25711397449230)⟩,⟨powerIntervalFromScaled (28967077970287413/62500000000000000:ℚ) (3224698669516,3230195009687), powerIntervalFromScaled (495159747855813283/1000000000000000000:ℚ) (3554326198475,3559862986075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634), powerIntervalFromScaled (8602639373/4837171200:ℚ) (33891075348295,34086762259796)⟩,⟨powerIntervalFromScaled (80578301985006163/62500000000000000:ℚ) (14525798521581,14533973524155), powerIntervalFromScaled (1332696228912413283/1000000000000000000:ℚ) (15250721945536,15260424894301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8485214997215,8491761089968), powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919)⟩ ![
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (29750929160671,29904326582273), powerIntervalFromScaled (57411418781/34263296000:ℚ) (29870230897779,30024810229221)⟩,⟨powerIntervalFromScaled (881209326435925289/1000000000000000000:ℚ) (8301813885861,8304139147336), powerIntervalFromScaled (183584362580232333/200000000000000000:ℚ) (8815789354595,8817461519552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12092928000:ℚ) (25597656630059,25711397449230), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25707856790545,25822610523331)⟩,⟨powerIntervalFromScaled (465882073374725289/1000000000000000000:ℚ) (3249394301483,3254895367968), powerIntervalFromScaled (99540368462432333/200000000000000000:ℚ) (3581213513013,3586751510101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (33891075348295,34086762259796), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152)⟩,⟨powerIntervalFromScaled (1295223945198325289/1000000000000000000:ℚ) (14624766226493,14633146665802), powerIntervalFromScaled (267772207218852333/200000000000000000:ℚ) (15354502124121,15364428131500)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919), powerIntervalFromScaled (239/256:ℚ) (8638461517588,8644399380591)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (29870230897779,30024810229221), powerIntervalFromScaled (345118164623/205579776000:ℚ) (29989784898648,30145550916172)⟩,⟨powerIntervalFromScaled (884512816028033521/1000000000000000000:ℚ) (8347656475690,8349925386187), powerIntervalFromScaled (460687832904819587/500000000000000000:ℚ) (8864650434808,8866258126648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25707856790545,25822610523331), powerIntervalFromScaled (21438513921/13705318400:ℚ) (25818307081066,25934078282966)⟩,⟨powerIntervalFromScaled (468275405304633521/1000000000000000000:ℚ) (3273990811132,3279496304176), powerIntervalFromScaled (250114201244519587/500000000000000000:ℚ) (3608000788380,3613539688372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34183214631542,34381980310638)⟩,⟨powerIntervalFromScaled (1301187666742233521/1000000000000000000:ℚ) (14723825452249,14732412531074), powerIntervalFromScaled (672509302628119587/500000000000000000:ℚ) (15458384650104,15468534997019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8638461517588,8644399380591), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (29989784898648,30145550916172), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30109591220321,30266548706096)⟩,⟨powerIntervalFromScaled (443900505385563277/500000000000000000:ℚ) (8393367090741,8395579435757), powerIntervalFromScaled (231203550933179707/250000000000000000:ℚ) (8913380755145,8914923743306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/13705318400:ℚ) (25818307081066,25934078282966), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098)⟩,⟨powerIntervalFromScaled (235326614506463277/500000000000000000:ℚ) (3298486735405,3303996360499), powerIntervalFromScaled (125684853158229707/250000000000000000:ℚ) (3634686505637,3640226007529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34183214631542,34381980310638), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028)⟩,⟨powerIntervalFromScaled (653571992030263277/500000000000000000:ℚ) (14822974678262,14831769592183), powerIntervalFromScaled (337792230706479707/250000000000000000:ℚ) (15562367959817,15572743919793)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (241/256:ℚ) (8793164027828,8798474988434)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30109591220321,30266548706096), powerIntervalFromScaled (115472489499/68526592000:ℚ) (30229649919747,30387803661856)⟩,⟨powerIntervalFromScaled (445536948030693127/500000000000000000:ℚ) (8438944254173,8441099826352), powerIntervalFromScaled (928237410588743939/1000000000000000000:ℚ) (8961978774514,8963456835936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098), powerIntervalFromScaled (322877012689/205579776000:ℚ) (26039958294925,26157778126574)⟩,⟨powerIntervalFromScaled (236507765130943127/500000000000000000:ℚ) (3322880625397,3328394093246), powerIntervalFromScaled (505234857060543939/1000000000000000000:ℚ) (3661269159822,3666808968166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028), powerIntervalFromScaled (147431440289/82231910400:ℚ) (34476678916125,34678549308945)⟩,⟨powerIntervalFromScaled (656546442441293127/500000000000000000:ℚ) (14922212391673,14931216329077), powerIntervalFromScaled (1357311975297643939/1000000000000000000:ℚ) (15666450497311,15677053336488)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8793164027828,8798474988434), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (30229649919747,30387803661856), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30349961053782,30509315846215)⟩,⟨powerIntervalFromScaled (447165728679954629/500000000000000000:ℚ) (8484386499060,8486485098161), powerIntervalFromScaled (232911317591841067/250000000000000000:ℚ) (9010442961765,9011855880858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322877012689/205579776000:ℚ) (26039958294925,26157778126574), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26151159339354,26270010344121)⟩,⟨powerIntervalFromScaled (237681147438854629/500000000000000000:ℚ) (3347171046200,3352688072699), powerIntervalFromScaled (126928680039491067/250000000000000000:ℚ) (3687747259799,3693287084671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (34476678916125,34678549308945), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853)⟩,⟨powerIntervalFromScaled (659517178498854629/500000000000000000:ℚ) (15021537087267,15030751229360), powerIntervalFromScaled (340861937307791067/250000000000000000:ℚ) (15770630714263,15781461691405)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (243/256:ℚ) (8949324106138,8953989351558)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30349961053782,30509315846215), powerIntervalFromScaled (347716772371/205579776000:ℚ) (30470524679187,30631085321833)⟩,⟨powerIntervalFromScaled (448786840096177949/500000000000000000:ℚ) (8529692368317,8531733801183), powerIntervalFromScaled (467518883564223321/500000000000000000:ℚ) (9058771795605,9060119364218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26151159339354,26270010344121), powerIntervalFromScaled (324176316563/205579776000:ℚ) (26262610755997,26382497514353)⟩,⟨powerIntervalFromScaled (238846754374777949/500000000000000000:ℚ) (3371356576744,3376876882949), powerIntervalFromScaled (255089493190223321/500000000000000000:ℚ) (3714119328106,3719658885078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853), powerIntervalFromScaled (148024725763/82231910400:ℚ) (34771468843333,34976469963064)⟩,⟨powerIntervalFromScaled (662484194127527949/500000000000000000:ℚ) (15120947267400,15130372788220), powerIntervalFromScaled (684788115625773321/500000000000000000:ℚ) (15874907069908,15885967436414)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8949324106138,8953989351558), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (30470524679187,30631085321833), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30591340852629,30753112151268)⟩,⟨powerIntervalFromScaled (900800550148073587/1000000000000000000:ℚ) (8574860414619,8576844495146), powerIntervalFromScaled (469207442500861939/500000000000000000:ℚ) (9106963764533,9108245781923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324176316563/205579776000:ℚ) (26262610755997,26382497514353), powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764)⟩,⟨powerIntervalFromScaled (480009157829073587/1000000000000000000:ℚ) (3395435809649,3400959121745), powerIntervalFromScaled (256313820125661939/500000000000000000:ℚ) (3740383900807,3745922910919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (34771468843333,34976469963064), powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733)⟩,⟨powerIntervalFromScaled (1330894966562673587/1000000000000000000:ℚ) (15220441441915,15230079508341), powerIntervalFromScaled (687848704024111939/500000000000000000:ℚ) (15979278030954,15990569030867)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (245/256:ℚ) (9106943319365,9110943897556)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30591340852629,30753112151268), powerIntervalFromScaled (69803215249/41115955200:ℚ) (30712409630685,30875396396976)⟩,⟨powerIntervalFromScaled (226003013219851859/250000000000000000:ℚ) (8619889200330,8621815749434), powerIntervalFromScaled (941776608186343707/1000000000000000000:ℚ) (9155017366768,9156233639566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764), powerIntervalFromScaled (108491873479/68526592000:ℚ) (26486264946928,26608236978736)⟩,⟨powerIntervalFromScaled (120577307032401859/250000000000000000:ℚ) (3419407351066,3424933400342), powerIntervalFromScaled (515060666362343707/1000000000000000000:ℚ) (3766539527356,3772077717085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35067585052186,35275742978865)⟩,⟨powerIntervalFromScaled (334203519971701859/250000000000000000:ℚ) (15320018128063,15329869899827), powerIntervalFromScaled (1381811266375243707/1000000000000000000:ℚ) (16083742071521,16095264941541)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9106943319365,9110943897556), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (69803215249/41115955200:ℚ) (30712409630685,30875396396976), powerIntervalFromScaled (10284286123/6046464000:ℚ) (30833731069835,30997938121312)⟩,⟨powerIntervalFromScaled (181441634820397497/200000000000000000:ℚ) (8664777297440,8666646143025), powerIntervalFromScaled (189024584189945663/200000000000000000:ℚ) (9202931110166,9204081452351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108491873479/68526592000:ℚ) (26486264946928,26608236978736), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26598467841453,26721489405533)⟩,⟨powerIntervalFromScaled (96918741145257497/200000000000000000:ℚ) (3443269820547,3448798343363), powerIntervalFromScaled (103495609874365663/200000000000000000:ℚ) (3792584770445,3798121871677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35067585052186,35275742978865), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309)⟩,⟨powerIntervalFromScaled (268545143250417497/200000000000000000:ℚ) (15419675850436,15429742480134), powerIntervalFromScaled (277583558609885663/200000000000000000:ℚ) (16188297673045,16200053642536)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (247/256:ℚ) (9266023223178,9269340043721)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (30833731069835,30997938121312), powerIntervalFromScaled (116771793373/68526592000:ℚ) (30955305226470,31120737386531)⟩,⟨powerIntervalFromScaled (910388899593126551/1000000000000000000:ℚ) (8709523287478,8711334264407), powerIntervalFromScaled (948453807627899881/1000000000000000000:ℚ) (9250703512171,9251787745033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26598467841453,26721489405533), powerIntervalFromScaled (326774924311/205579776000:ℚ) (26710921348665,26834997050304)⟩,⟨powerIntervalFromScaled (486862576754926551/1000000000000000000:ℚ) (3467021850890,3472552588653), powerIntervalFromScaled (519879774005199881/1000000000000000000:ℚ) (3818518205880,3824053955880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309), powerIntervalFromScaled (149211296711/82231910400:ℚ) (35365028179453,35576369059762)⟩,⟨powerIntervalFromScaled (1348629863740326551/1000000000000000000:ℚ) (15519413140886,15529695773990), powerIntervalFromScaled (1394016974950999881/1000000000000000000:ℚ) (16292943324225,16304933615228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9266023223178,9269340043721), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (116771793373/68526592000:ℚ) (30955305226470,31120737386531), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31077132156887,31243794254786)⟩,⟨powerIntervalFromScaled (14274284612377643/15625000000000000:ℚ) (8754125761459,8755878711519), powerIntervalFromScaled (475884626312020059/500000000000000000:ℚ) (9298333099728,9299351051840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (26710921348665,26834997050304), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085)⟩,⟨powerIntervalFromScaled (15284869606614661/31250000000000000:ℚ) (3490662088008,3496194787135), powerIntervalFromScaled (261132912526970059/500000000000000000:ℚ) (3844338422441,3849872563825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (35365028179453,35576369059762), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771)⟩,⟨powerIntervalFromScaled (42328953452827161/31250000000000000:ℚ) (15619228538458,15629728313326), powerIntervalFromScaled (700054399511270059/500000000000000000:ℚ) (16397677520940,16409903348184)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (249/256:ℚ) (9426565362237,9429179197200)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31077132156887,31243794254786), powerIntervalFromScaled (351614683993/205579776000:ℚ) (31199211917292,31367108788130)⟩,⟨powerIntervalFromScaled (2291760266999133/2500000000000000:ℚ) (8798583319810,8800278091682), powerIntervalFromScaled (477534620204175983/500000000000000000:ℚ) (9345818409224,9346769916409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085), powerIntervalFromScaled (65614845637/41115955200:ℚ) (26936580440471,27062778257796)⟩,⟨powerIntervalFromScaled (1228383609882633/2500000000000000:ℚ) (3514189190797,3519723602693), powerIntervalFromScaled (262318093687475983/500000000000000000:ℚ) (3870044021753,3875576302456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771), powerIntervalFromScaled (29960916437/16446382080:ℚ) (35663798859673,35878348906729)⟩,⟨powerIntervalFromScaled (3401039111745383/2500000000000000:ℚ) (15719120589318,15729838637208), powerIntervalFromScaled (703096626134125983/500000000000000000:ℚ) (16502498766180,16514961337090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9426565362237,9429179197200), powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679)⟩ ![
    ⟨⟨powerIntervalFromScaled (351614683993/205579776000:ℚ) (31199211917292,31367108788130), powerIntervalFromScaled (11742144531/6852659200:ℚ) (31321544563799,31490681048517)⟩,⟨powerIntervalFromScaled (919838560376707849/1000000000000000000:ℚ) (8842894572299,8844531021526), powerIntervalFromScaled (958353755517595747/1000000000000000000:ℚ) (9393157986424,9394042891724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (26936580440471,27062778257796), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27049786144459,27177051952245)⟩,⟨powerIntervalFromScaled (493575412694607849/1000000000000000000:ℚ) (3537601830998,3543137712020), powerIntervalFromScaled (526990845890395747/1000000000000000000:ℚ) (3895633618163,3901163791408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (35663798859673,35878348906729), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882)⟩,⟨powerIntervalFromScaled (1366297254614807849/1000000000000000000:ℚ) (15819087846677,15830025291754), powerIntervalFromScaled (1412270321754095747/1000000000000000000:ℚ) (16607405569983,16620106084692)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679), powerIntervalFromScaled (251/256:ℚ) (9588571270355,9590462755148)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (31321544563799,31490681048517), powerIntervalFromScaled (352913987867/205579776000:ℚ) (31444130152432,31614511097802)⟩,⟨powerIntervalFromScaled (230739390486153797/250000000000000000:ℚ) (8887058137974,8888636126929), powerIntervalFromScaled (961622782554638089/1000000000000000000:ℚ) (9440350386407,9441168540051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27049786144459,27177051952245), powerIntervalFromScaled (109791177353/68526592000:ℚ) (27163242699930,27291581128127)⟩,⟨powerIntervalFromScaled (123945430002653797/250000000000000000:ℚ) (3560898693067,3566435804497), powerIntervalFromScaled (529329785587138089/1000000000000000000:ℚ) (3921105838613,3926633662885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882), powerIntervalFromScaled (50132622553/27410636800:ℚ) (35963897725166,36181683218321)⟩,⟨powerIntervalFromScaled (343042832136828797/250000000000000000:ℚ) (15919128870723,15930286830076), powerIntervalFromScaled (1418339994606538089/1000000000000000000:ℚ) (16712396449357,16725336100717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9588571270355,9590462755148), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (352913987867/205579776000:ℚ) (31444130152432,31614511097802), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31566968739122,31738598997739)⟩,⟨powerIntervalFromScaled (463030548792335967/500000000000000000:ℚ) (8931072645104,8932592042956), powerIntervalFromScaled (192975261237447401/200000000000000000:ℚ) (9487394173491,9488145432865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (27163242699930,27291581128127), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022)⟩,⟨powerIntervalFromScaled (248986176167235967/500000000000000000:ℚ) (3584078474064,3589616582079), powerIntervalFromScaled (106330598303107401/200000000000000000:ℚ) (3946459322516,3951984561527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (35963897725166,36181683218321), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992)⟩,⟨powerIntervalFromScaled (689018927429035967/500000000000000000:ℚ) (16019242228564,16030621812212), powerIntervalFromScaled (284880451602507401/200000000000000000:ℚ) (16817469928219,16830649901811)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (253/256:ℚ) (9752042470668,9753192104880)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31566968739122,31738598997739), powerIntervalFromScaled (118071097247/68526592000:ℚ) (31690060379712,31862944809984)⟩,⟨powerIntervalFromScaled (11614364417962341/12500000000000000:ℚ) (8974936731099,8976397413785), powerIntervalFromScaled (242028577787057281/250000000000000000:ℚ) (9534287921184,9534972150796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022), powerIntervalFromScaled (330672835933/205579776000:ℚ) (27390908602970,27521406186398)⟩,⟨powerIntervalFromScaled (6251841201962341/12500000000000000:ℚ) (3607139883513,3612678759153), powerIntervalFromScaled (133490112197407281/250000000000000000:ℚ) (3971692721645,3977215144305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992), powerIntervalFromScaled (150991153133/82231910400:ℚ) (36265325406053,36486372690689)⟩,⟨powerIntervalFromScaled (17298710274544841/12500000000000000:ℚ) (16119426494142,16131028805050), powerIntervalFromScaled (357614274804682281/250000000000000000:ℚ) (16922624537327,16936046011470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9752042470668,9753192104880), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (118071097247/68526592000:ℚ) (31690060379712,31862944809984), powerIntervalFromScaled (177431471839/102789888000:ℚ) (31813405129953,31987548596095)⟩,⟨powerIntervalFromScaled (466110857850435063/500000000000000000:ℚ) (9018649042469,9020050892659), powerIntervalFromScaled (242834195558685077/250000000000000000:ℚ) (9581030212117,9581647283568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (27390908602970,27521406186398), powerIntervalFromScaled (649651937/403097600:ℚ) (27505118069107,27636702199614)⟩,⟨powerIntervalFromScaled (251153269013335063/500000000000000000:ℚ) (3630081643296,3635621062434), powerIntervalFromScaled (134063035646660077/250000000000000000:ℚ) (3996804700013,4002324080401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (36265325406053,36486372690689), powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058)⟩,⟨powerIntervalFromScaled (694874109167485063/500000000000000000:ℚ) (16219680248188,16231506382273), powerIntervalFromScaled (359126126382760077/250000000000000000:ℚ) (17027858814212,17041522959978)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (255/256:ℚ) (9916980475786,9917368624016)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (31813405129953,31987548596095), powerIntervalFromScaled (71102519123/41115955200:ℚ) (31937003045506,32112410417532)⟩,⟨powerIntervalFromScaled (58454923164602481/62500000000000000:ℚ) (9062208234747,9063551141812), powerIntervalFromScaled (487271852153980057/500000000000000000:ℚ) (9627619637986,9628169429936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27505118069107,27636702199614), powerIntervalFromScaled (331972139807/205579776000:ℚ) (27619578623865,27752253955913)⟩,⟨powerIntervalFromScaled (31528129034314981/62500000000000000:ℚ) (3652902487528,3658442230839), powerIntervalFromScaled (269264029073030057/500000000000000000:ℚ) (4021793933761,4027310051093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058), powerIntervalFromScaled (151584438607/82231910400:ℚ) (36568082530272,36792418017599)⟩,⟨powerIntervalFromScaled (87224502031052481/62500000000000000:ℚ) (16320002078141,16332053124288), powerIntervalFromScaled (721272232157330057/500000000000000000:ℚ) (17133171303126,17147079284346)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9916980475786,9917368624016), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (71102519123/41115955200:ℚ) (31937003045506,32112410417532), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (469160152275187231/500000000000000000:ℚ) (9105612972433,9106896832414), powerIntervalFromScaled (488867531145844283/500000000000000000:ℚ) (9674054799481,9674537197621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (27619578623865,27752253955913), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (253288931193137231/500000000000000000:ℚ) (3675601162449,3681141015379), powerIntervalFromScaled (270394090384544283/500000000000000000:ℚ) (4046659111047,4052171749644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (36568082530272,36792418017599), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (700714126513487231/500000000000000000:ℚ) (16420390578086,16432667618159), powerIntervalFromScaled (724288481496094283/500000000000000000:ℚ) (17238560554954,17252713528230)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T4Pack4Fast.wy smallRowParametersB2T4Pack4Fast.wz smallRowParametersB2T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(6127074273129/8000000000000:ℚ),(4396642273129/8000000000000:ℚ),(43379/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (12240313/401523000:ℚ) (5903300134,6112995039)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280297255306294931/500000000000000000:ℚ) (4266649555818,4272121560172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (747574441/6424368000:ℚ) (102377658767,104603677551)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263379335741044931/500000000000000000:ℚ) (3893108027391,3898638419910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5903300134,6112995039), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (110601489136501279/250000000000000000:ℚ) (3011309425037,3016752830555), powerIntervalFromScaled (217367505739867783/250000000000000000:ℚ) (8139563749878,8142085383105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (102377658767,104603677551), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (102171792586801279/250000000000000000:ℚ) (2679691967255,2685007273792), powerIntervalFromScaled (214955646774042783/250000000000000000:ℚ) (8006996298626,8009674774444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (80140240644451279/250000000000000000:ℚ) (1874345343452,1879073616520), powerIntervalFromScaled (206501593044417783/250000000000000000:ℚ) (7547873675110,7551069490823)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1100577834244,1112039451530)⟩,⟨powerIntervalFromScaled (189266112978376071/250000000000000000:ℚ) (6639265707318,6643358901804), powerIntervalFromScaled (862245703502718553/1000000000000000000:ℚ) (8040227206670,8042866674186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1458077259571,1471317666381)⟩,⟨powerIntervalFromScaled (180284157607101071/250000000000000000:ℚ) (6180800208876,6185276690434), powerIntervalFromScaled (828752584082318553/1000000000000000000:ℚ) (7584833866565,7587989556066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022)⟩,⟨powerIntervalFromScaled (154705338041076071/250000000000000000:ℚ) (4934544061189,4939791508804), powerIntervalFromScaled (741004817617718553/1000000000000000000:ℚ) (6433034162772,6437305865871)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1100577834244,1112039451530), powerIntervalFromScaled (497627963/1284873600:ℚ) (1325972476619,1338610002163)⟩,⟨powerIntervalFromScaled (79836660703929091/100000000000000000:ℚ) (7179123146477,7182704179118), powerIntervalFromScaled (852085864259563913/1000000000000000000:ℚ) (7901189773703,7903991066232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1458077259571,1471317666381), powerIntervalFromScaled (437175413/1007744000:ℚ) (1688343195444,1702502180245)⟩,⟨powerIntervalFromScaled (76197738923109091/100000000000000000:ℚ) (6702771097497,6706807369756), powerIntervalFromScaled (816335921726863913/1000000000000000000:ℚ) (7418184615631,7421519068667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126)⟩,⟨powerIntervalFromScaled (65248521364299091/100000000000000000:ℚ) (5334626417015,5339672890455), powerIntervalFromScaled (714325034832963913/1000000000000000000:ℚ) (6095071843492,6099614431293)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1325972476619,1338610002163), powerIntervalFromScaled (674132563/1606092000:ℚ) (1573752774488,1587474507535)⟩,⟨powerIntervalFromScaled (160379648219731407/200000000000000000:ℚ) (7225909153158,7229442857950), powerIntervalFromScaled (171099134761559081/200000000000000000:ℚ) (7947766332076,7950513820794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1688343195444,1702502180245), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1936591888796,1951575455489)⟩,⟨powerIntervalFromScaled (153097629260651407/200000000000000000:ℚ) (6748270229110,6752265162105), powerIntervalFromScaled (163851720385059081/200000000000000000:ℚ) (7457304277435,7460597267904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126), powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872)⟩,⟨powerIntervalFromScaled (129753609772991407/200000000000000000:ℚ) (5289960178741,5295031391933), powerIntervalFromScaled (142005286165039081/200000000000000000:ℚ) (6041169002599,6045752228798)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1573752774488,1587474507535), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1706111768187,1720335206761)⟩,⟨powerIntervalFromScaled (814683455001983611/1000000000000000000:ℚ) (7396095785116,7399453513021), powerIntervalFromScaled (168563150565581793/200000000000000000:ℚ) (7775008504159,7777953477010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1936591888796,1951575455489), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2067507370071,2082864077503)⟩,⟨powerIntervalFromScaled (778430567927783611/1000000000000000000:ℚ) (6916852351314,6920690119261), powerIntervalFromScaled (161306368279421793/200000000000000000:ℚ) (7287441204366,7290911971680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3269182834418,3286388014289)⟩,⟨powerIntervalFromScaled (658078174249183611/1000000000000000000:ℚ) (5402058972086,5407067031940), powerIntervalFromScaled (138004550786501793/200000000000000000:ℚ) (5792360557980,5797121889371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1706111768187,1720335206761), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1844154242151,1858849389986)⟩,⟨powerIntervalFromScaled (812994581539731331/1000000000000000000:ℚ) (7373542126208,7376923516451), powerIntervalFromScaled (841097864342907863/1000000000000000000:ℚ) (7751696853363,7754668035391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2067507370071,2082864077503), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2202974625842,2218676367131)⟩,⟨powerIntervalFromScaled (777011883825231331/1000000000000000000:ℚ) (6898308228947,6902163590255), powerIntervalFromScaled (804958304154507863/1000000000000000000:ℚ) (7266526614397,7270018861949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3269182834418,3286388014289), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035)⟩,⟨powerIntervalFromScaled (653015363234831331/1000000000000000000:ℚ) (5341006608382,5346049501940), powerIntervalFromScaled (684790757719807863/1000000000000000000:ℚ) (5727839727682,5732644648299)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1844154242151,1858849389986), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2137397030743,2152936797098)⟩,⟨powerIntervalFromScaled (795170233490433143/1000000000000000000:ℚ) (7136862636628,7140486025307), powerIntervalFromScaled (2651883918897653/3125000000000000:ℚ) (7853704010572,7856559732341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2202974625842,2218676367131), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2487634685154,2503936357218)⟩,⟨powerIntervalFromScaled (760070277478433143/1000000000000000000:ℚ) (6678096468617,6682154965584), powerIntervalFromScaled (5079505097988431/6250000000000000:ℚ) (7369888265023,7373273478989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876)⟩,⟨powerIntervalFromScaled (628751102212633143/1000000000000000000:ℚ) (5051514110195,5056707677703), powerIntervalFromScaled (269094492247441/390625000000000:ℚ) (5778271840458,5783042782606)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2137397030743,2152936797098), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2453687934637,2469926475271)⟩,⟨powerIntervalFromScaled (784918026772091117/1000000000000000000:ℚ) (7001855208728,7005611378479), powerIntervalFromScaled (838309373766997991/1000000000000000000:ℚ) (7713904994540,7716918441753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2487634685154,2503936357218), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2790708197180,2807480236697)⟩,⟨powerIntervalFromScaled (751162650629491117/1000000000000000000:ℚ) (6563234798226,6567394940068), powerIntervalFromScaled (803285608325897991/1000000000000000000:ℚ) (7244315199939,7247830160543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4177185642013,4194340316415)⟩,⟨powerIntervalFromScaled (612476642657691117/1000000000000000000:ℚ) (4860266291704,4865545795139), powerIntervalFromScaled (672066401641397991/1000000000000000000:ℚ) (5571893893083,5576799630627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2453687934637,2469926475271), powerIntervalFromScaled (882523/1606092:ℚ) (2793222021533,2809997290787)⟩,⟨powerIntervalFromScaled (77008372250075097/100000000000000000:ℚ) (6807977406261,6811917391731), powerIntervalFromScaled (823463688045234071/1000000000000000000:ℚ) (7513704319948,7516936989995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2790708197180,2807480236697), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3112324869752,3129426861862)⟩,⟨powerIntervalFromScaled (73814076539325097/100000000000000000:ℚ) (6396474839516,6400777159137), powerIntervalFromScaled (789761661790934071/1000000000000000000:ℚ) (7065536211372,7069230233289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4177185642013,4194340316415), powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356)⟩,⟨powerIntervalFromScaled (59204561404385097/100000000000000000:ℚ) (4623549701329,4628919841719), powerIntervalFromScaled (651113917307634071/1000000000000000000:ℚ) (5318134619859,5323190293528)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2793222021533,2809997290787), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4387350467370,4404353097024)⟩,⟨powerIntervalFromScaled (156893887866577167/250000000000000000:ℚ) (5037620621408,5042820803759), powerIntervalFromScaled (834921334976874469/1000000000000000000:ℚ) (7668067316088,7671131653064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3112324869752,3129426861862), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4586624840599,4603439634034)⟩,⟨powerIntervalFromScaled (151916724441327167/250000000000000000:ℚ) (4804199580173,4809502150707), powerIntervalFromScaled (803011050154974469/1000000000000000000:ℚ) (7240671476174,7244190153027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6351116696335,6364666894006)⟩,⟨powerIntervalFromScaled (107886042942027167/250000000000000000:ℚ) (2903135840171,2908543814036), powerIntervalFromScaled (656888537815674469/1000000000000000000:ℚ) (5387693180515,5392709530631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4387350467370,4404353097024), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (344477476631612769/500000000000000000:ℚ) (5779173663854,5783943992361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4586624840599,4603439634034), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (334513757970162769/500000000000000000:ℚ) (5534854830563,5539783555549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6351116696335,6364666894006), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (246289165183362769/500000000000000000:ℚ) (3527089521350,3532624771669)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187610956519073929/250000000000000000:ℚ) (6553993615752,6558161804765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187610956519073929/250000000000000000:ℚ) (6553993615752,6558161804765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1748465559921/2000000000000:ℚ) (8205266545364,8207709238568)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22233017525794,22316968235672)⟩,⟨powerIntervalFromScaled (280569999644750969/1000000000000000000:ℚ) (1540576688542,1544918805284), powerIntervalFromScaled (211594294135017783/250000000000000000:ℚ) (7823408229020,7826298451165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19982474447839,20047832411693)⟩,⟨powerIntervalFromScaled (117819895280550969/1000000000000000000:ℚ) (429649404026,431689059208), powerIntervalFromScaled (154865898535542783/250000000000000000:ℚ) (4942082916952,4947327016616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988)⟩,⟨powerIntervalFromScaled (451372755680750969/1000000000000000000:ℚ) (3101560911574,3107029393026), powerIntervalFromScaled (247183608242917783/250000000000000000:ℚ) (9834646253569,9834893004975)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22233017525794,22316968235672), powerIntervalFromScaled (978180511/642436800:ℚ) (24383038404468,24485766780452)⟩,⟨powerIntervalFromScaled (14650926282215721/25000000000000000:ℚ) (4554657976424,4560051110408), powerIntervalFromScaled (906492002904642599/1000000000000000000:ℚ) (8654712497277,8656594311592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19982474447839,20047832411693), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21787608987226,21867790307700)⟩,⟨powerIntervalFromScaled (9024568587328221/25000000000000000:ℚ) (2232305506604,2237348292303), powerIntervalFromScaled (644694355629442599/1000000000000000000:ℚ) (5241148285081,5246245885439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305)⟩,⟨powerIntervalFromScaled (18179306688503221/25000000000000000:ℚ) (6257082579845,6261498735066), powerIntervalFromScaled (1030692619089942599/1000000000000000000:ℚ) (10454255109290,10454955023801)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24383038404468,24485766780452), powerIntervalFromScaled (79676453/50190375:ℚ) (26638161606448,26761555001313)⟩,⟨powerIntervalFromScaled (174453159905526279/250000000000000000:ℚ) (5888853270549,5893547399981), powerIntervalFromScaled (520398284619221949/500000000000000000:ℚ) (10605199292052,10606138440801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21787608987226,21867790307700), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23675407896100,23771852351622)⟩,⟨powerIntervalFromScaled (109567424474476279/250000000000000000:ℚ) (2969966561932,2975397128043), powerIntervalFromScaled (370913152134671949/500000000000000000:ℚ) (6443532670834,6447795524172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092)⟩,⟨powerIntervalFromScaled (205224277734476279/250000000000000000:ℚ) (7479264318906,7482533898843), powerIntervalFromScaled (572317933908171949/500000000000000000:ℚ) (12195811627160,12199460614623)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26638161606448,26761555001313), powerIntervalFromScaled (10406976421/6424368000:ℚ) (27805302231230,27939752948113)⟩,⟨powerIntervalFromScaled (867929049631306661/1000000000000000000:ℚ) (8118342119721,8120889080130), powerIntervalFromScaled (527622239905094931/500000000000000000:ℚ) (10822235505130,10823524310681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23675407896100,23771852351622), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24650428824707,24755557287265)⟩,⟨powerIntervalFromScaled (571653678596506661/1000000000000000000:ℚ) (4391097679603,4396539081129), powerIntervalFromScaled (368412456862694931/500000000000000000:ℚ) (6379700536506,6384016798694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970)⟩,⟨powerIntervalFromScaled (970795049818406661/1000000000000000000:ℚ) (9573167202688,9573795595533), powerIntervalFromScaled (574035362897944931/500000000000000000:ℚ) (12249629004838,12253375401748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (27805302231230,27939752948113), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28998914834469,29144914961863)⟩,⟨powerIntervalFromScaled (231677182530131493/250000000000000000:ℚ) (8940266189774,8941773308183), powerIntervalFromScaled (1120251862763213563/1000000000000000000:ℚ) (11815948071247,11818919794654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24650428824707,24755557287265), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25646260991610,25760448283865)⟩,⟨powerIntervalFromScaled (152805347367056493/250000000000000000:ℚ) (4845613831501,4850899457643), powerIntervalFromScaled (781805194963413563/1000000000000000000:ℚ) (6961027357140,6964822914227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138)⟩,⟨powerIntervalFromScaled (254661870416081493/250000000000000000:ℚ) (10275217238357,10275637661380), powerIntervalFromScaled (1201507222090713563/1000000000000000000:ℚ) (13096541203473,13101866541697)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28998914834469,29144914961863), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30219062475636,30377110633747)⟩,⟨powerIntervalFromScaled (246396289626183097/250000000000000000:ℚ) (9788580118725,9788894871959), powerIntervalFromScaled (1185395740949459363/1000000000000000000:ℚ) (12839289679347,12844126412035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25646260991610,25760448283865), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26662951104234,26786576857251)⟩,⟨powerIntervalFromScaled (162579943554708097/250000000000000000:ℚ) (5308591401323,5313652363724), powerIntervalFromScaled (826342363299859363/1000000000000000000:ℚ) (7552392540660,7555583464990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978)⟩,⟨powerIntervalFromScaled (266512171357658097/250000000000000000:ℚ) (10985451279326,10987007369759), powerIntervalFromScaled (1254520261272559363/1000000000000000000:ℚ) (13954405287147,13961414325089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30219062475636,30377110633747), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31465807133961,31636408376245)⟩,⟨powerIntervalFromScaled (1044553061531844223/1000000000000000000:ℚ) (10661494027238,10662523231283), powerIntervalFromScaled (250133966314780247/200000000000000000:ℚ) (13891513432557,13898396268366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26662951104234,26786576857251), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27700545115321,27833993700253)⟩,⟨powerIntervalFromScaled (688941924391644223/1000000000000000000:ℚ) (5779012822205,5783783260171), powerIntervalFromScaled (174085672794940247/200000000000000000:ℚ) (8152770567640,8155276397057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978), powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049)⟩,⟨powerIntervalFromScaled (1112991467783044223/1000000000000000000:ℚ) (11703586993897,11706361894177), powerIntervalFromScaled (261420297610860247/200000000000000000:ℚ) (14822266534432,14831059960394)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31465807133961,31636408376245), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32739209747210,32922875465231)⟩,⟨powerIntervalFromScaled (220721485903199813/200000000000000000:ℚ) (11558869856326,11561393657018), powerIntervalFromScaled (658034085206042781/500000000000000000:ℚ) (14971924478814,14981033499438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27700545115321,27833993700253), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28759088248510,28902748710461)⟩,⟨powerIntervalFromScaled (145416245530399813/200000000000000000:ℚ) (6255929731439,6260346808816), powerIntervalFromScaled (457027747467542781/500000000000000000:ℚ) (8761195991395,8762939711834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771)⟩,⟨powerIntervalFromScaled (231893788184959813/200000000000000000:ℚ) (12428757665160,12432830847667), powerIntervalFromScaled (679621454783042781/500000000000000000:ℚ) (15699212325243,15709886795111)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32739209747210,32922875465231), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34039330248379,34236578079806)⟩,⟨powerIntervalFromScaled (581371747813663277/500000000000000000:ℚ) (12480372348007,12484540417381), powerIntervalFromScaled (1381585086302082257/1000000000000000000:ℚ) (16079873587948,16091387853105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28759088248510,28902748710461), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29838625022615,29992891016566)⟩,⟨powerIntervalFromScaled (382365672878663277/500000000000000000:ℚ) (6738453815021,6742457706065), powerIntervalFromScaled (957216379978082257/1000000000000000000:ℚ) (9376756364717,9377664386081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028)⟩,⟨powerIntervalFromScaled (602737250049363277/500000000000000000:ℚ) (13160136338125,13165583646557), powerIntervalFromScaled (1410936868024282257/1000000000000000000:ℚ) (16584368334623,16597016511562)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34039330248379,34236578079806), powerIntervalFromScaled (23106247649/12848736000:ℚ) (34699428169841,34903663099583)⟩,⟨powerIntervalFromScaled (1257681107067273587/1000000000000000000:ℚ) (14006101456991,14013214551813), powerIntervalFromScaled (1379823354361443939/1000000000000000000:ℚ) (16049751885841,16061199197887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29838625022615,29992891016566), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30386279750114,30545997554233)⟩,⟨powerIntervalFromScaled (837610584490873587/1000000000000000000:ℚ) (7704443722581,7707467707469), powerIntervalFromScaled (944056799826443939/1000000000000000000:ℚ) (9187657293368,9188828693535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028), powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733)⟩,⟨powerIntervalFromScaled (1286726193082673587/1000000000000000000:ℚ) (14483985660255,14492074173460), powerIntervalFromScaled (1402050782576443939/1000000000000000000:ℚ) (16431110277296,16443411504363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (34699428169841,34903663099583), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35366227600438,35577581340022)⟩,⟨powerIntervalFromScaled (40248953422789661/31250000000000000:ℚ) (14504506608414,14512637546193), powerIntervalFromScaled (1411995102490943707/1000000000000000000:ℚ) (16602649944423,16615339650979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30386279750114,30545997554233), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30939199274688,31104469003384)⟩,⟨powerIntervalFromScaled (13385182305571393/15625000000000000:ℚ) (7963576622314,7966305754084), powerIntervalFromScaled (964683868827143707/1000000000000000000:ℚ) (9484609572351,9485364801086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771)⟩,⟨powerIntervalFromScaled (40936243900483411/31250000000000000:ℚ) (14869920954634,14878814626420), powerIntervalFromScaled (1426955940365843707/1000000000000000000:ℚ) (16861794269608,16875075918799)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35366227600438,35577581340022), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36039735764379,36258340781521)⟩,⟨powerIntervalFromScaled (659135421192635967/500000000000000000:ℚ) (15008761486482,15017948535357), powerIntervalFromScaled (722096219873725983/500000000000000000:ℚ) (17161941341553,17175916105833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30939199274688,31104469003384), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31497388973040,31668311299793)⟩,⟨powerIntervalFromScaled (437784004905135967/500000000000000000:ℚ) (8223716561160,8226136944729), powerIntervalFromScaled (492594745787325983/500000000000000000:ℚ) (9782797388844,9783120655438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992)⟩,⟨powerIntervalFromScaled (666536417964335967/500000000000000000:ℚ) (15257055407721,15266771938747), powerIntervalFromScaled (725872106597275983/500000000000000000:ℚ) (17293975804175,17308257988743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36039735764379,36258340781521), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (674296788218837231/500000000000000000:ℚ) (15518799521319,15529080822526), powerIntervalFromScaled (369103691103982281/250000000000000000:ℚ) (17727558751434,17742861110822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31497388973040,31668311299793), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (447179448651887231/500000000000000000:ℚ) (8484769612186,8486867729402), powerIntervalFromScaled (251393215928857281/250000000000000000:ℚ) (10081999341432,10082123422343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (678032271219287231/500000000000000000:ℚ) (15645297148813,15655853793119), powerIntervalFromScaled (369103691103982281/250000000000000000:ℚ) (17727558751434,17742861110822)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (461763727/1070728000:ℚ) (1667237979629,1681319261646)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (1017471559/3212184000:ℚ) (864047404631,874038074064)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1667237979629,1681319261646), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2611320652931,2627834131292)⟩,⟨powerIntervalFromScaled (63026346511526279/250000000000000000:ℚ) (1316162586242,1320184910742), powerIntervalFromScaled (546571526896542599/1000000000000000000:ℚ) (4110508877618,4116011533726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (864047404631,874038074064), powerIntervalFromScaled (536919011/1284873600:ℚ) (1558953065093,1572615516737)⟩,⟨powerIntervalFromScaled (89406811875401279/250000000000000000:ℚ) (2201834421478,2206854013380), powerIntervalFromScaled (626890584396342599/1000000000000000000:ℚ) (5029530853966,5034734861405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525), powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176)⟩,⟨powerIntervalFromScaled (102322140464426279/250000000000000000:ℚ) (2685497212292,2690815271572), powerIntervalFromScaled (669241344064242599/1000000000000000000:ℚ) (5537458456248,5542385577505)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2611320652931,2627834131292), powerIntervalFromScaled (499341369/856582400:ℚ) (3168024223764,3185167015572)⟩,⟨powerIntervalFromScaled (392826369050250969/1000000000000000000:ℚ) (2528051034223,2533287603278), powerIntervalFromScaled (535464391625697619/1000000000000000000:ℚ) (3988166942048,3993687395745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1558953065093,1572615516737), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1988336619350,2003472500040)⟩,⟨powerIntervalFromScaled (510995820603450969/1000000000000000000:ℚ) (3722874201337,3728413606977), powerIntervalFromScaled (640701150409497619/1000000000000000000:ℚ) (5193441807636,5198564536980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053)⟩,⟨powerIntervalFromScaled (564925873702150969/1000000000000000000:ℚ) (4315253449436,4320714142926), powerIntervalFromScaled (692110111345597619/1000000000000000000:ℚ) (5818166356504,5822909950674)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3168024223764,3185167015572), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (12960841063474783/31250000000000000:ℚ) (2738370468529,2743712734769), powerIntervalFromScaled (138314482649117783/250000000000000000:ℚ) (4184726744500,4190215923339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1988336619350,2003472500040), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (17053484775043533/31250000000000000:ℚ) (4100993815081,4106498053989), powerIntervalFromScaled (167806672759467783/250000000000000000:ℚ) (5561651274558,5566563406090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (2345148968505051/3906250000000000:ℚ) (4719402350354,4724737934640), powerIntervalFromScaled (181241024610817783/250000000000000000:ℚ) (6229139496652,6233577913280)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4110823991097,4128016484484)⟩,⟨powerIntervalFromScaled (113866687154526071/250000000000000000:ℚ) (3143050331030,3148529006762), powerIntervalFromScaled (32808803847777599/62500000000000000:ℚ) (3873352067698,3878884090256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2737177577194,2753878298688)⟩,⟨powerIntervalFromScaled (148220141799426071/250000000000000000:ℚ) (4633149134681,4638515948026), powerIntervalFromScaled (40987663392058849/62500000000000000:ℚ) (5374590512296,5379614373519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055)⟩,⟨powerIntervalFromScaled (161822176015251071/250000000000000000:ℚ) (5272217574044,5277298457381), powerIntervalFromScaled (44394846234833849/62500000000000000:ℚ) (6044814549786,6049395050266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4110823991097,4128016484484), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4454131791528,4471076109405)⟩,⟨powerIntervalFromScaled (28395883178610897/62500000000000000:ℚ) (3131554460515,3137030394646), powerIntervalFromScaled (522754393307018553/1000000000000000000:ℚ) (3849632249788,3855166029072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2737177577194,2753878298688), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3015099188139,3032118688217)⟩,⟨powerIntervalFromScaled (37389367061035897/62500000000000000:ℚ) (4694801102360,4700145837457), powerIntervalFromScaled (660119034697318553/1000000000000000000:ℚ) (5426732499407,5431726186579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055), powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022)⟩,⟨powerIntervalFromScaled (40749668556004647/62500000000000000:ℚ) (5328725372505,5333775146764), powerIntervalFromScaled (714425139894618553/1000000000000000000:ℚ) (6096328950022,6100870581488)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4454131791528,4471076109405), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4631272008222,4648039084995)⟩,⟨powerIntervalFromScaled (46742369875609091/100000000000000000:ℚ) (3265230925622,3270734874171), powerIntervalFromScaled (251436600349082551/500000000000000000:ℚ) (3636110103696,3641649629395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3015099188139,3032118688217), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3159416310575,3176553099728)⟩,⟨powerIntervalFromScaled (61457229728279091/100000000000000000:ℚ) (4884760256707,4890029376777), powerIntervalFromScaled (323388230518532551/500000000000000000:ℚ) (5266078413297,5271162621728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2627116108338,2643654623844)⟩,⟨powerIntervalFromScaled (66786214487119091/100000000000000000:ℚ) (5520671876031,5525609304784), powerIntervalFromScaled (350233883499982551/500000000000000000:ℚ) (5921858692664,5926529287931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4631272008222,4648039084995), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4812081447955,4828634844115)⟩,⟨powerIntervalFromScaled (463867858590493569/1000000000000000000:ℚ) (3228740142201,3234237275261), powerIntervalFromScaled (499016446861763913/1000000000000000000:ℚ) (3595143322231,3600681826330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3159416310575,3176553099728), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3307317997281,3324542855012)⟩,⟨powerIntervalFromScaled (614277057500793569/1000000000000000000:ℚ) (4881307112865,4886577707983), powerIntervalFromScaled (646202016626463913/1000000000000000000:ℚ) (5259196505332,5264284428347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2627116108338,2643654623844), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126)⟩,⟨powerIntervalFromScaled (666988949389393569/1000000000000000000:ℚ) (5510052442531,5514996352331), powerIntervalFromScaled (699432036850163913/1000000000000000000:ℚ) (5908976680118,5913656493765)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4812081447955,4828634844115), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4996568697774,5012871233851)⟩,⟨powerIntervalFromScaled (91871713693411407/200000000000000000:ℚ) (3182654339473,3188141977074), powerIntervalFromScaled (494203350664371391/1000000000000000000:ℚ) (3544227369357,3549763623730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3307317997281,3324542855012), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3458814271993,3476097130342)⟩,⟨powerIntervalFromScaled (122607195763591407/200000000000000000:ℚ) (4866799938892,4872076690734), powerIntervalFromScaled (644679695731771391/1000000000000000000:ℚ) (5240972888986,5246070582931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2938848565129,2955793084219)⟩,⟨powerIntervalFromScaled (133013276686051407/200000000000000000:ℚ) (5486694123774,5491652180781), powerIntervalFromScaled (697345004815371391/1000000000000000000:ℚ) (5883046310894,5887744552187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4996568697774,5012871233851), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5184742212603,5200755979171)⟩,⟨powerIntervalFromScaled (453897719648269759/1000000000000000000:ℚ) (3127128568429,3132603430125), powerIntervalFromScaled (97687210338459081/200000000000000000:ℚ) (3483524720478,3489056852902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3458814271993,3476097130342), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3613914974787,3631224931947)⟩,⟨powerIntervalFromScaled (610850824370669759/1000000000000000000:ℚ) (4841290969303,4846578389082), powerIntervalFromScaled (128442298854079081/200000000000000000:ℚ) (5211469312563,5216582623215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2938848565129,2955793084219), powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872)⟩,⟨powerIntervalFromScaled (662095674578169759/1000000000000000000:ℚ) (5450663942199,5455643527784), powerIntervalFromScaled (138841612991359081/200000000000000000:ℚ) (5844140172667,5848865740334)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5184742212603,5200755979171), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5376610319539,5392296686921)⟩,⟨powerIntervalFromScaled (447487306985983611/1000000000000000000:ℚ) (3062348736094,3067806815130), powerIntervalFromScaled (96343361803281793/200000000000000000:ℚ) (3413227938283,3418753306231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3613914974787,3631224931947), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3772629769170,3789935102608)⟩,⟨powerIntervalFromScaled (607723465417283611/1000000000000000000:ℚ) (4804857771086,4810160076512), powerIntervalFromScaled (127759906559601793/200000000000000000:ℚ) (5170772543882,5175906983438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3269182834418,3286388014289)⟩,⟨powerIntervalFromScaled (658078174249183611/1000000000000000000:ℚ) (5402058972086,5407067031940), powerIntervalFromScaled (138004550786501793/200000000000000000:ℚ) (5792360557980,5797121889371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5376610319539,5392296686921), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5572181221933,5587500849617)⟩,⟨powerIntervalFromScaled (440129435576631331/1000000000000000000:ℚ) (2988532403334,2993968841683), powerIntervalFromScaled (474048009207707863/1000000000000000000:ℚ) (3333560415301,3339075480587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3772629769170,3789935102608), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3934968148748,3952236327862)⟩,⟨powerIntervalFromScaled (603655887752131331/1000000000000000000:ℚ) (4757603376822,4762924369687), powerIntervalFromScaled (634446064244607863/1000000000000000000:ℚ) (5118994512811,5124155137573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3269182834418,3286388014289), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035)⟩,⟨powerIntervalFromScaled (653015363234831331/1000000000000000000:ℚ) (5341006608382,5346049501940), powerIntervalFromScaled (684790757719807863/1000000000000000000:ℚ) (5727839727682,5732644648299)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5572181221933,5587500849617), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5974463630911,5988928959730)⟩,⟨powerIntervalFromScaled (411571017227233143/1000000000000000000:ℚ) (2707566402355,2712894754366), powerIntervalFromScaled (743437743857889/1562500000000000:ℚ) (3351709445299,3357227107222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3934968148748,3952236327862), powerIntervalFromScaled (574496653/856582400:ℚ) (4270552825841,4287645932914)⟩,⟨powerIntervalFromScaled (581699319908833143/1000000000000000000:ℚ) (4505129807076,4510538504600), powerIntervalFromScaled (3997009146172181/6250000000000000:ℚ) (5179374965823,5184504979208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876)⟩,⟨powerIntervalFromScaled (628751102212633143/1000000000000000000:ℚ) (5051514110195,5056707677703), powerIntervalFromScaled (269094492247441/390625000000000:ℚ) (5778271840458,5783042782606)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5974463630911,5988928959730), powerIntervalFromScaled (536919011/642436800:ℚ) (6823810078777,6836064429544)⟩,⟨powerIntervalFromScaled (348304231344791117/1000000000000000000:ℚ) (2117881015093,2122833391521), powerIntervalFromScaled (471386118417834071/1000000000000000000:ℚ) (3306048624455,3311559469713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4270552825841,4287645932914), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405)⟩,⟨powerIntervalFromScaled (531718292958691117/1000000000000000000:ℚ) (3947172723102,3952697885816), powerIntervalFromScaled (641777198924834071/1000000000000000000:ℚ) (5206283500926,5211399530593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876), powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356)⟩,⟨powerIntervalFromScaled (572872836763591117/1000000000000000000:ℚ) (4404886819915,4410324501271), powerIntervalFromScaled (688849806309034071/1000000000000000000:ℚ) (5777875663786,5782646875444)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6823810078777,6836064429544), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (222654496061262769/500000000000000000:ℚ) (3040435122935,3045887060042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (314564726725562769/500000000000000000:ℚ) (5055988340439,5061179765476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (335167500342862769/500000000000000000:ℚ) (5550781232762,5555700118927)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15784714908876,15818737575212)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1135459393803/2500000000000:ℚ) (3130029213196,3135504778809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15784714908876,15818737575212), powerIntervalFromScaled (574496653/428291200:ℚ) (18638137253853,18692956232884)⟩,⟨powerIntervalFromScaled (309808466565683611/1000000000000000000:ℚ) (1782555019856,1787186768386), powerIntervalFromScaled (682748104797334071/1000000000000000000:ℚ) (5702712736885,5707534337873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15425762236230,15457333919105)⟩,⟨powerIntervalFromScaled (16764420874783611/1000000000000000000:ℚ) (24368903441,24590545268), powerIntervalFromScaled (359185873419434071/1000000000000000000:ℚ) (2215971527603,2221001958739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387)⟩,⟨powerIntervalFromScaled (87050205584083611/1000000000000000000:ℚ) (275208102984,276699990586), powerIntervalFromScaled (476703073747634071/1000000000000000000:ℚ) (3361074340892,3366593284779)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18638137253853,18692956232884), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20159019947610,20225794533091)⟩,⟨powerIntervalFromScaled (54066133264089091/100000000000000000:ℚ) (4045262266108,4050775106236), powerIntervalFromScaled (151058474955759081/200000000000000000:ℚ) (6616407159854,6620520620237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15425762236230,15457333919105), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16804660818443,16845856585440)⟩,⟨powerIntervalFromScaled (21942383087859091/100000000000000000:ℚ) (1072923113234,1076533026415), powerIntervalFromScaled (83459716002739081/200000000000000000:ℚ) (2763200692179,2768553794259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18232543388581,18284271748214)⟩,⟨powerIntervalFromScaled (33613008394709091/100000000000000000:ℚ) (2009841504112,2014699975355), powerIntervalFromScaled (112228019258219081/200000000000000000:ℚ) (4272762064435,4278232691910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20159019947610,20225794533091), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440)⟩,⟨powerIntervalFromScaled (157197597956876071/250000000000000000:ℚ) (5051978674370,5057172019701), powerIntervalFromScaled (860743455560718553/1000000000000000000:ℚ) (8019620001894,8022283683671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16804660818443,16845856585440), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (73338619727701071/250000000000000000:ℚ) (1644988536869,1649462166960), powerIntervalFromScaled (508246795538718553/1000000000000000000:ℚ) (3693436320937,3698976111954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18232543388581,18284271748214), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (109035683981151071/250000000000000000:ℚ) (2948778522569,2954202173547), powerIntervalFromScaled (680379572377218553/1000000000000000000:ℚ) (5673621421311,5678462126352)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440), powerIntervalFromScaled (443741869/302323200:ℚ) (22558848974589,22645584054345)⟩,⟨powerIntervalFromScaled (751614994826501103/1000000000000000000:ℚ) (6569052257910,6573207323905), powerIntervalFromScaled (219809689601842783/250000000000000000:ℚ) (8274506830400,8276865477789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (11591833963/8565824000:ℚ) (18990306344743,19047842909817)⟩,⟨powerIntervalFromScaled (401915928774101103/1000000000000000000:ℚ) (2614607773427,2619890912492), powerIntervalFromScaled (129866160988642783/250000000000000000:ℚ) (3814031650421,3819567653197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (14535494113/10278988800:ℚ) (20845693226942,20918047088660)⟩,⟨powerIntervalFromScaled (572718684810101103/1000000000000000000:ℚ) (4403142537810,4408580693347), powerIntervalFromScaled (176621265459717783/250000000000000000:ℚ) (5996877057186,6001493134968)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22558848974589,22645584054345), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23390528312823,23484471222066)⟩,⟨powerIntervalFromScaled (6212428671825727/7812500000000000:ℚ) (7137135223368,7140758340047), powerIntervalFromScaled (231904045242753889/250000000000000000:ℚ) (8953153115073,8954642997029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (18990306344743,19047842909817), powerIntervalFromScaled (1041916289/755808000:ℚ) (19750279574328,19813785681524)⟩,⟨powerIntervalFromScaled (6849009484517079/15625000000000000:ℚ) (2970633875178,2976064655376), powerIntervalFromScaled (140136906729203889/250000000000000000:ℚ) (4266124421818,4271596543847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/10278988800:ℚ) (20845693226942,20918047088660), powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597)⟩,⟨powerIntervalFromScaled (19496102975906033/31250000000000000:ℚ) (4993968535847,4999189125697), powerIntervalFromScaled (190738158306028889/250000000000000000:ℚ) (6715400283737,6719425127885)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23390528312823,23484471222066), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24238130563922,24339564073513)⟩,⟨powerIntervalFromScaled (2618485805824119/3125000000000000:ℚ) (7708571104305,7711590494388), powerIntervalFromScaled (975172864270097619/1000000000000000000:ℚ) (9636768425247,9637304965646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19750279574328,19813785681524), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20526023970959,20595766892988)⟩,⟨powerIntervalFromScaled (2961816150088863/6250000000000000:ℚ) (3331931325766,3337446150712), powerIntervalFromScaled (600793146217597619/1000000000000000000:ℚ) (4724435838608,4729769526806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597), powerIntervalFromScaled (296642737/201548800:ℚ) (22690780042032,22778648916008)⟩,⟨powerIntervalFromScaled (1054145397357997/1562500000000000:ℚ) (5603483286171,5608369125833), powerIntervalFromScaled (819081348519597619/1000000000000000000:ℚ) (7454929887664,7458225403536)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24238130563922,24339564073513), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24667912836504,24773198717369)⟩,⟨powerIntervalFromScaled (450766947740268597/500000000000000000:ℚ) (8585136058595,8587107041582), powerIntervalFromScaled (978124202568345117/1000000000000000000:ℚ) (9679721797120,9680195947484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20526023970959,20595766892988), powerIntervalFromScaled (72799263463/51394944000:ℚ) (20919821138142,20992783792030)⟩,⟨powerIntervalFromScaled (265161618092118597/500000000000000000:ℚ) (3931941099491,3937467848995), powerIntervalFromScaled (600082710034445117/1000000000000000000:ℚ) (4716216296432,4721553076715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22690780042032,22778648916008), powerIntervalFromScaled (30554201911/20557977600:ℚ) (23164982590261,23256956667816)⟩,⟨powerIntervalFromScaled (373399421645768597/500000000000000000:ℚ) (6507198144569,6511406781477), powerIntervalFromScaled (826499997613045117/1000000000000000000:ℚ) (7554512920014,7557701547769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24667912836504,24773198717369), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25101687844005,25210898021977)⟩,⟨powerIntervalFromScaled (922754354257850969/1000000000000000000:ℚ) (8884178667691,8885760478331), powerIntervalFromScaled (100076029348063703/100000000000000000:ℚ) (10011174381463,10011191230933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (20919821138142,20992783792030), powerIntervalFromScaled (122414859/85658240:ℚ) (21317573966191,21393824480622)⟩,⟨powerIntervalFromScaled (547945184421650969/1000000000000000000:ℚ) (4125721462831,4131221519565), powerIntervalFromScaled (61905293934513703/100000000000000000:ℚ) (4937262085383,4942508327939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30554201911/20557977600:ℚ) (23164982590261,23256956667816), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988)⟩,⟨powerIntervalFromScaled (772461329633550969/1000000000000000000:ℚ) (6838934126773,6842845312958), powerIntervalFromScaled (85372457128173703/100000000000000000:ℚ) (7923562868118,7926338367290)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25101687844005,25210898021977), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25539459528054,25652666334535)⟩,⟨powerIntervalFromScaled (7373095555331671/7812500000000000:ℚ) (9183352655736,9184529983809), powerIntervalFromScaled (1023181958312942599/1000000000000000000:ℚ) (10342501303306,10343026213881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21317573966191,21393824480622), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21719286674596,21798893608813)⟩,⟨powerIntervalFromScaled (8833513176578967/15625000000000000:ℚ) (4319964220885,4325423774180), powerIntervalFromScaled (637804685740742599/1000000000000000000:ℚ) (5158925600696,5164066100574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988), powerIntervalFromScaled (2076499159/1370531840:ℚ) (24128947350864,24229407944166)⟩,⟨powerIntervalFromScaled (6234565746194171/7812500000000000:ℚ) (7174595076645,7178180665518), powerIntervalFromScaled (880856119276042599/1000000000000000000:ℚ) (8296917213122,8299248471270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25539459528054,25652666334535), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25981231801978,26098507971381)⟩,⟨powerIntervalFromScaled (482269043231034469/500000000000000000:ℚ) (9482500251300,9483258485988), powerIntervalFromScaled (261346895039201023/250000000000000000:ℚ) (10674013030667,10675062322564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21719286674596,21798893608813), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22124963450131,22207995791005)⟩,⟨powerIntervalFromScaled (291260400558134469/500000000000000000:ℚ) (4514496142540,4519901959353), powerIntervalFromScaled (164084090529801023/250000000000000000:ℚ) (5381029394068,5386049570197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1370531840:ℚ) (24128947350864,24229407944166), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745)⟩,⟨powerIntervalFromScaled (411743434371534469/500000000000000000:ℚ) (7514015604644,7517247939999), powerIntervalFromScaled (226973312673301023/250000000000000000:ℚ) (8674408613672,8676265032630)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25981231801978,26098507971381), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26427008551231,26548427218458)⟩,⟨powerIntervalFromScaled (985098517024067861/1000000000000000000:ℚ) (9781467937396,9781793160488), powerIntervalFromScaled (1067375583154010783/1000000000000000000:ℚ) (11005550068386,11007139327174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22124963450131,22207995791005), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22534608447390,22621135606536)⟩,⟨powerIntervalFromScaled (599471681839367861/1000000000000000000:ℚ) (4709150546596,4714489967700), powerIntervalFromScaled (674646421961810783/1000000000000000000:ℚ) (5603402215723,5608288106793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25113698175744,25223017519854)⟩,⟨powerIntervalFromScaled (848847491019567861/1000000000000000000:ℚ) (7857036282184,7859888198478), powerIntervalFromScaled (934834613293610783/1000000000000000000:ℚ) (9055875374732,9057226870835)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26427008551231,26548427218458), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26651399810793,26774917276992)⟩,⟨powerIntervalFromScaled (508817093242495983/500000000000000000:ℚ) (10260200819759,10260598013926), powerIntervalFromScaled (213278665014737559/200000000000000000:ℚ) (10990670477463,10992235175631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22534608447390,22621135606536), powerIntervalFromScaled (151445394359/102789888000:ℚ) (22740920318807,22829221048398)⟩,⟨powerIntervalFromScaled (314197088050445983/500000000000000000:ℚ) (5047294408895,5052489991534), powerIntervalFromScaled (134364740442857559/200000000000000000:ℚ) (5568932874424,5573840463305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25113698175744,25223017519854), powerIntervalFromScaled (12755637691/8223191040:ℚ) (25363139243479,25474732006418)⟩,⟨powerIntervalFromScaled (443151574468145983/500000000000000000:ℚ) (8372534745087,8374772916014), powerIntervalFromScaled (187274959603257559/200000000000000000:ℚ) (9077841622127,9079163297710)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26651399810793,26774917276992), powerIntervalFromScaled (819326371/513949440:ℚ) (26876793633816,27002428331771)⟩,⟨powerIntervalFromScaled (25696881994713221/25000000000000000:ℚ) (10412289945294,10412923930842), powerIntervalFromScaled (67318308941736449/62500000000000000:ℚ) (11153098011610,11154932453690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (22740920318807,22829221048398), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22948225789312,23038317600245)⟩,⟨powerIntervalFromScaled (15920683264748221/25000000000000000:ℚ) (5147295441225,5152441850730), powerIntervalFromScaled (42542616869698949/62500000000000000:ℚ) (5677331711983,5682169992959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/8223191040:ℚ) (25363139243479,25474732006418), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305)⟩,⟨powerIntervalFromScaled (22476230576428221/25000000000000000:ℚ) (8550336761645,8552352025682), powerIntervalFromScaled (59351712757573949/62500000000000000:ℚ) (9267554400862,9268615226260)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26876793633816,27002428331771), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27103190498328,27230960910192)⟩,⟨powerIntervalFromScaled (519030194058160111/500000000000000000:ℚ) (10564254908273,10565128841047), powerIntervalFromScaled (543868580063171949/500000000000000000:ℚ) (11315437941867,11317545550450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22948225789312,23038317600245), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23156525369411,23248425824884)⟩,⟨powerIntervalFromScaled (322601801832960111/500000000000000000:ℚ) (5247242272667,5252336615902), powerIntervalFromScaled (344741825797771949/500000000000000000:ℚ) (5785701664317,5790467544568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305), powerIntervalFromScaled (64371473929/41115955200:ℚ) (25865930523850,25982141127938)⟩,⟨powerIntervalFromScaled (455884668248660111/500000000000000000:ℚ) (8728966049884,8730751774293), powerIntervalFromScaled (481427590950471949/500000000000000000:ℚ) (9458161242006,9458954110711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27103190498328,27230960910192), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27330590880695,27460515537833)⟩,⟨powerIntervalFromScaled (262047336817150911/250000000000000000:ℚ) (10716077961114,10717194912124), powerIntervalFromScaled (109832579454727717/100000000000000000:ℚ) (11477671864372,11480055973648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23156525369411,23248425824884), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23365819567692,23459546283033)⟩,⟨powerIntervalFromScaled (163380708594225911/250000000000000000:ℚ) (5347116160596,5352155615383), powerIntervalFromScaled (69822886906727717/100000000000000000:ℚ) (5894023436940,5898713898174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64371473929/41115955200:ℚ) (25865930523850,25982141127938), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26119282184868,26237837360525)⟩,⟨powerIntervalFromScaled (231115837455200911/250000000000000000:ℚ) (8908404597154,8909954211003), powerIntervalFromScaled (97605797681647717/100000000000000000:ℚ) (9649643803262,9650161672229)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27330590880695,27460515537833), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27558995255625,27691092738472)⟩,⟨powerIntervalFromScaled (529130997482821569/500000000000000000:ℚ) (10867741578482,10869104534358), powerIntervalFromScaled (1108858666752811979/1000000000000000000:ℚ) (11639781596785,11642445452979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23365819567692,23459546283033), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23576108890845,23671679533337)⟩,⟨powerIntervalFromScaled (330892431832671569/500000000000000000:ℚ) (5446898677106,5451880491864), powerIntervalFromScaled (706917346239311979/1000000000000000000:ℚ) (6002278044052,6006890142153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26119282184868,26237837360525), powerIntervalFromScaled (21654919801/13705318400:ℚ) (26373938820469,26494862434081)⟩,⟨powerIntervalFromScaled (468565562691471569/500000000000000000:ℚ) (9088634671072,9089941665157), powerIntervalFromScaled (989235636313711979/1000000000000000000:ℚ) (9841984016731,9842219906316)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27558995255625,27691092738472), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27788404096191,27922693034098)⟩,⟨powerIntervalFromScaled (534139085402074663/500000000000000000:ℚ) (11019228452567,11020840316024), powerIntervalFromScaled (279833899810752633/250000000000000000:ℚ) (11801749173696,11804695935506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23576108890845,23671679533337), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23787393843675,23884826132392)⟩,⟨powerIntervalFromScaled (334994767163074663/500000000000000000:ℚ) (5546571699784,5551493193153), powerIntervalFromScaled (178887227268102633/250000000000000000:ℚ) (6110446799765,6114977664428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21654919801/13705318400:ℚ) (26373938820469,26494862434081), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460)⟩,⟨powerIntervalFromScaled (474886263644274663/500000000000000000:ℚ) (9269638810339,9270696737096), powerIntervalFromScaled (250597002444802633/250000000000000000:ℚ) (10035111074049,10035164080162)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27788404096191,27922693034098), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28018817873835,28155316944923)⟩,⟨powerIntervalFromScaled (1078237716218193197/1000000000000000000:ℚ) (11170521488609,11172385078901), powerIntervalFromScaled (1129756416550169129/1000000000000000000:ℚ) (11963556842205,11966789581242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23787393843675,23884826132392), powerIntervalFromScaled (155343305981/102789888000:ℚ) (23999674929117,24098986634749)⟩,⟨powerIntervalFromScaled (678136690966593197/1000000000000000000:ℚ) (5646117402951,5650975963411), powerIntervalFromScaled (724123385532769129/1000000000000000000:ℚ) (6218511309722,6222958144076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460), powerIntervalFromScaled (3856355581/2418585600:ℚ) (26887169880114,27012902264379)⟩,⟨powerIntervalFromScaled (962387421353693197/1000000000000000000:ℚ) (9451399816052,9452202289463), powerIntervalFromScaled (1015514948495769129/1000000000000000000:ℚ) (10228817693717,10229166448578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28018817873835,28155316944923), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28250237058383,28388964989394)⟩,⟨powerIntervalFromScaled (544070237219448249/500000000000000000:ℚ) (11321603800540,11323721853928), powerIntervalFromScaled (1140120945194459487/1000000000000000000:ℚ) (12125187057658,12128708758894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (23999674929117,24098986634749), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24212952648251,24314161592942)⟩,⟨powerIntervalFromScaled (343113089983548249/500000000000000000:ℚ) (5745518249344,5750311334823), powerIntervalFromScaled (732640605549259487/1000000000000000000:ℚ) (6326453463153,6330813543383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2418585600:ℚ) (26887169880114,27012902264379), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27145745729340,27273918593450)⟩,⟨powerIntervalFromScaled (487487837533398249/500000000000000000:ℚ) (9633900743399,9634441438893), powerIntervalFromScaled (1028616305600059487/1000000000000000000:ℚ) (10423322532845,10423973826339)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28250237058383,28388964989394), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28482662118056,28623637684210)⟩,⟨powerIntervalFromScaled (1097986290455898739/1000000000000000000:ℚ) (11472458706801,11474833877024), powerIntervalFromScaled (1150429013642438213/1000000000000000000:ℚ) (12286622479569,12290436041781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24212952648251,24314161592942), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24427227500315,24530351557495)⟩,⟨powerIntervalFromScaled (694257849442698739/1000000000000000000:ℚ) (5844756982196,5849482119668), powerIntervalFromScaled (741100400970938213/1000000000000000000:ℚ) (6434255425304,6438526100258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27145745729340,27273918593450), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27405629403563,27536266908197)⟩,⟨powerIntervalFromScaled (987537157551598739/1000000000000000000:ℚ) (9817124893762,9817397548107), powerIntervalFromScaled (1041691936041138213/1000000000000000000:ℚ) (10618608600608,10619569159538)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28482662118056,28623637684210), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28716093519484,28859335544331)⟩,⟨powerIntervalFromScaled (276943752745226279/250000000000000000:ℚ) (11623069726336,11625704585075), powerIntervalFromScaled (145085056533136823/125000000000000000:ℚ) (12447845967655,12451954203879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24427227500315,24530351557495), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24642499982721,24747557076943)⟩,⟨powerIntervalFromScaled (175557887301701279/250000000000000000:ℚ) (5943816617711,5948471402791), powerIntervalFromScaled (93687825690786823/125000000000000000:ℚ) (6541899630230,6546078321019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27405629403563,27536266908197), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092)⟩,⟨powerIntervalFromScaled (250017934882901279/250000000000000000:ℚ) (10001054218380,10001055807198), powerIntervalFromScaled (131842712067649323/125000000000000000:ℚ) (10814659140598,10815935628780)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28716093519484,28859335544331), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28950531727713,29096059082992)⟩,⟨powerIntervalFromScaled (1117506484411647203/1000000000000000000:ℚ) (11773420574709,11776317612059), powerIntervalFromScaled (585437546649044931/500000000000000000:ℚ) (12608840578042,12613246216023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24642499982721,24747557076943), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24858770591071,24965778697842)⟩,⟨powerIntervalFromScaled (710147130735347203/1000000000000000000:ℚ) (6042680437898,6047262534421), powerIntervalFromScaled (378923527391544931/500000000000000000:ℚ) (6649368773910,6653452973506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092), powerIntervalFromScaled (889928211/548212736:ℚ) (27929323046369,28064962605572)⟩,⟨powerIntervalFromScaled (1012579293295147203/1000000000000000000:ℚ) (10185395282371,10185677255247), powerIntervalFromScaled (533882722778044931/500000000000000000:ℚ) (11011457623894,11013056642263)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28950531727713,29096059082992), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29185977206222,29333808811715)⟩,⟨powerIntervalFromScaled (1127180560796835179/1000000000000000000:ℚ) (11923495160364,11926656785311), powerIntervalFromScaled (590506385401631303/500000000000000000:ℚ) (12769589559590,12774295242240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24858770591071,24965778697842), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25076039819166,25185016964792)⟩,⟨powerIntervalFromScaled (718004447132635179/1000000000000000000:ℚ) (6141331983741,6145839123346), powerIntervalFromScaled (383066793055481303/500000000000000000:ℚ) (6756645807712,6760633080531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (27929323046369,28064962605572), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28193134417715,28331311536070)⟩,⟨powerIntervalFromScaled (1025059692662435179/1000000000000000000:ℚ) (10370404797254,10370973234106), powerIntervalFromScaled (540381521619381303/500000000000000000:ℚ) (11208987742476,11210915829187)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29185977206222,29333808811715), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29422430416929,29572585240320)⟩,⟨powerIntervalFromScaled (1136797091802561131/1000000000000000000:ℚ) (12073277581032,12076706121927), powerIntervalFromScaled (1191093320630823367/1000000000000000000:ℚ) (12930076350359,12935084636215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25076039819166,25185016964792), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25294308159024,25405272420445)⟩,⟨powerIntervalFromScaled (725803353096961131/1000000000000000000:ℚ) (6239755048679,6244185030373), powerIntervalFromScaled (774362038643323367/1000000000000000000:ℚ) (6863713932121,6867601913606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28193134417715,28331311536070), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28458256419628,28598995548037)⟩,⟨powerIntervalFromScaled (1037512812951861131/1000000000000000000:ℚ) (10556067038170,10556927958062), powerIntervalFromScaled (1093734351402523367/1000000000000000000:ℚ) (11407233402905,11409497033449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29422430416929,29572585240320), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29659891820205,29812388876941)⟩,⟨powerIntervalFromScaled (1146355930679406661/1000000000000000000:ℚ) (12222752120253,12226449825286), powerIntervalFromScaled (1201116580383402611/1000000000000000000:ℚ) (13090284574195,13095597937878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25294308159024,25405272420445), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25513576100894,25626545605522)⟩,⟨powerIntervalFromScaled (733543704888906661/1000000000000000000:ℚ) (6337933672399,6342284362127), powerIntervalFromScaled (782532253241502611/1000000000000000000:ℚ) (6970556590766,6974342986964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28458256419628,28598995548037), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970)⟩,⟨powerIntervalFromScaled (1049938530949306661/1000000000000000000:ℚ) (10742366491980,10743525853254), powerIntervalFromScaled (1106679233486302611/1000000000000000000:ℚ) (11606178720294,11608784307611)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29659891820205,29812388876941), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29898361874886,30053220228033)⟩,⟨powerIntervalFromScaled (1444821165288361/1250000000000000:ℚ) (12371903244022,12375872281706), powerIntervalFromScaled (1211082389380213563/1000000000000000000:ℚ) (13250198037429,13255818870106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25513576100894,25626545605522), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25733844133265,25848837058830)⟩,⟨powerIntervalFromScaled (463265850187243/625000000000000:ℚ) (6435852134901,6440121465106), powerIntervalFromScaled (790644072459913563/1000000000000000000:ℚ) (7077157464717,7080840051846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970), powerIntervalFromScaled (67931186773/41115955200:ℚ) (28992435090710,29138371879432)⟩,⟨powerIntervalFromScaled (331980226524059/312500000000000:ℚ) (10929287851273,10930751551686), powerIntervalFromScaled (1119597554520113563/1000000000000000000:ℚ) (11805808012526,11808761907126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29898361874886,30053220228033), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30137841038281,30295079798387)⟩,⟨powerIntervalFromScaled (23305999055637183/20000000000000000:ℚ) (12520715597562,12524958057208), powerIntervalFromScaled (1220990588623142741/1000000000000000000:ℚ) (13409800725700,13415731335549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25733844133265,25848837058830), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25955112742886,26072147317274)⟩,⟨powerIntervalFromScaled (14976963572395183/20000000000000000:ℚ) (6533494950826,6537680920001), powerIntervalFromScaled (798697340511842741/1000000000000000000:ℚ) (7183500467019,7187077091034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (28992435090710,29138371879432), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076)⟩,⟨powerIntervalFromScaled (21494145487285183/20000000000000000:ℚ) (11116816008656,11118589885520), powerIntervalFromScaled (1132489181092042741/1000000000000000000:ℚ) (12006105794726,12009414284812)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30137841038281,30295079798387), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30378329766184,30537968091142)⟩,⟨powerIntervalFromScaled (1174684850150292409/1000000000000000000:ℚ) (12669174002191,12673691894397), powerIntervalFromScaled (61542051038183409/50000000000000000:ℚ) (13569076800880,13575319413556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25955112742886,26072147317274), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26177382414774,26296476915871)⟩,⟨powerIntervalFromScaled (756412020610792409/1000000000000000000:ℚ) (6630846864052,6634947536289), powerIntervalFromScaled (40334595161828409/50000000000000000:ℚ) (7289569737471,7293038313622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29531864583986,29683097696675)⟩,⟨powerIntervalFromScaled (1087050060418292409/1000000000000000000:ℚ) (11304936051262,11307025881590), powerIntervalFromScaled (57267699065848409/50000000000000000:ℚ) (12207056773973,12210726085572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30378329766184,30537968091142), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30619828512885,30781885607794)⟩,⟨powerIntervalFromScaled (296002870903981493/250000000000000000:ℚ) (12817263452307,12822058709433), powerIntervalFromScaled (1240633530069815963/1000000000000000000:ℚ) (13728010598094,13734567357197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26177382414774,26296476915871), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26400653632227,26521826387767)⟩,⟨powerIntervalFromScaled (190979187118731493/250000000000000000:ℚ) (6727892842492,6731906347031), powerIntervalFromScaled (814627608067115963/1000000000000000000:ℚ) (7395349637623,7398708150010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29531864583986,29683097696675), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138)⟩,⟨powerIntervalFromScaled (274841241349031493/250000000000000000:ℚ) (11493633255504,11496044756157), powerIntervalFromScaled (1158191824804215963/1000000000000000000:ℚ) (12408645844207,12412682141295)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30619828512885,30781885607794), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30862337731182,31026832848210)⟩,⟨powerIntervalFromScaled (1193279713893491067/1000000000000000000:ℚ) (12964969112472,12970043589131), powerIntervalFromScaled (1250367962395759363/1000000000000000000:ℚ) (13886586622862,13893459590408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26400653632227,26521826387767), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26624926876842,26748196264248)⟩,⟨powerIntervalFromScaled (771362225827691067/1000000000000000000:ℚ) (6824618073149,6828542603915), powerIntervalFromScaled (822504303999559363/1000000000000000000:ℚ) (7500824745993,7504071247116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30076550381530,30233179050537)⟩,⟨powerIntervalFromScaled (1111651872977791067/1000000000000000000:ℚ) (11682893082054,11685631909889), powerIntervalFromScaled (1171002582628459363/1000000000000000000:ℚ) (12610858081371,12615267466014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30862337731182,31026832848210), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31105857872389,31272810310637)⟩,⟨powerIntervalFromScaled (60124470155247833/50000000000000000:ℚ) (13112276314597,13117631788138), powerIntervalFromScaled (630022082575289839/500000000000000000:ℚ) (14044789548312,14051980705202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26624926876842,26748196264248), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26850202628523,26975587074756)⟩,⟨powerIntervalFromScaled (38937415883547833/50000000000000000:ℚ) (6921007957367,6924841772508), powerIntervalFromScaled (415160920781239839/500000000000000000:ℚ) (7605979853470,7609112463778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30076550381530,30233179050537), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129)⟩,⟨powerIntervalFromScaled (56195533406987833/50000000000000000:ℚ) (11872701171009,11875772923034), powerIntervalFromScaled (591893063649889839/500000000000000000:ℚ) (12813678738733,12818467251219)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31105857872389,31272810310637), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31350389386346,31519818491716)⟩,⟨powerIntervalFromScaled (1211640414752362743/1000000000000000000:ℚ) (13259170555207,13264808726203), powerIntervalFromScaled (1269661987268993063/1000000000000000000:ℚ) (14202604212496,14210115458989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26850202628523,26975587074756), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27076481365495,27203999346902)⟩,⟨powerIntervalFromScaled (786074890365762743/1000000000000000000:ℚ) (7017048106274,7020789527694), powerIntervalFromScaled (838080072787593063/1000000000000000000:ℚ) (7710799958917,7713816866348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30626497923805,30788621946378)⟩,⟨powerIntervalFromScaled (1136141237128862743/1000000000000000000:ℚ) (12063043337263,12066453550795), powerIntervalFromScaled (1196542332735193063/1000000000000000000:ℚ) (13017093242397,13022266861379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31350389386346,31519818491716), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31595932721432,31767857886491)⟩,⟨powerIntervalFromScaled (305183153423108097/250000000000000000:ℚ) (13405637492816,13411559985551), powerIntervalFromScaled (1279221279182592283/1000000000000000000:ℚ) (14360015615793,14367848771982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27076481365495,27203999346902), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27303763564317,27433433606478)⟩,⟨powerIntervalFromScaled (198335452901833097/250000000000000000:ℚ) (7112724336435,7116371749323), powerIntervalFromScaled (845778851181292283/1000000000000000000:ℚ) (7815270264953,7818169724470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30626497923805,30788621946378), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978)⟩,⟨powerIntervalFromScaled (287085866859583097/250000000000000000:ℚ) (12253905566079,12257659718895), powerIntervalFromScaled (1209271074231292283/1000000000000000000:ℚ) (13221087187000,13226651829635)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31595932721432,31767857886491), powerIntervalFromScaled (177507964877/102789888000:ℚ) (31842488324574,32016928988421)⟩,⟨powerIntervalFromScaled (307441466527729989/250000000000000000:ℚ) (13551662945366,13557871308324), powerIntervalFromScaled (257744378558300247/200000000000000000:ℚ) (14517008918390,14525165724677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27303763564317,27433433606478), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27532049699895,27663890377474)⟩,⟨powerIntervalFromScaled (200137237599854989/250000000000000000:ℚ) (7208022665657,7211574518014), powerIntervalFromScaled (170683606339360247/200000000000000000:ℚ) (7919376173894,7922156507027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31181712610331,31349432344876)⟩,⟨powerIntervalFromScaled (290129311945629989/250000000000000000:ℚ) (12445274008799,12449377519305), powerIntervalFromScaled (244394445687400247/200000000000000000:ℚ) (13425646331562,13431607853658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (31842488324574,32016928988421), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32090056641255,32267032289391)⟩,⟨powerIntervalFromScaled (154842504937267259/125000000000000000:ℚ) (13697232887761,13703728594119), powerIntervalFromScaled (259632736287524201/200000000000000000:ℚ) (14673569437849,14682051555422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27532049699895,27663890377474), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27761340245490,27895370182088)⟩,⟨powerIntervalFromScaled (100962022128779759/125000000000000000:ℚ) (7302929308984,7306384111145), powerIntervalFromScaled (172199494141464201/200000000000000000:ℚ) (8023103283874,8025762878243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31181712610331,31349432344876), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292)⟩,⟨powerIntervalFromScaled (146582808509229759/125000000000000000:ℚ) (12637134978761,12641593206150), powerIntervalFromScaled (246929134665544201/200000000000000000:ℚ) (13630756595509,13637120791673)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32090056641255,32267032289391), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32338638115528,32518168279720)⟩,⟨powerIntervalFromScaled (1247655002625399521/1000000000000000000:ℚ) (13842333449487,13849117897602), powerIntervalFromScaled (52301859995103037/40000000000000000:ℚ) (14829682646745,14838491658055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27761340245490,27895370182088), powerIntervalFromScaled (167037040847/102789888000:ℚ) (27991635672739,28127873540740)⟩,⟨powerIntervalFromScaled (814783363048899521/1000000000000000000:ℚ) (7397430674851,7400786999003), powerIntervalFromScaled (34740681039183037/40000000000000000:ℚ) (8126437385098,8128974693950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739)⟩,⟨powerIntervalFromScaled (1184779019400299521/1000000000000000000:ℚ) (12829474947356,12834293191772), powerIntervalFromScaled (49891651527179037/40000000000000000:ℚ) (13836404054837,13843176658623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32338638115528,32518168279720), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32588233190019,32770337448177)⟩,⟨powerIntervalFromScaled (1256510625521044223/1000000000000000000:ℚ) (13986950912280,13994025426182), powerIntervalFromScaled (32921755106439683/25000000000000000:ℚ) (14985334170386,14994471579629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (27991635672739,28127873540740), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28222936451655,28361400972085)⟩,⟨powerIntervalFromScaled (821810381242144223/1000000000000000000:ℚ) (7491513361377,7494769841080), powerIntervalFromScaled (21899413916209683/25000000000000000:ℚ) (8229364456259,8231777997989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739), powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049)⟩,⟨powerIntervalFromScaled (1196866794002144223/1000000000000000000:ℚ) (13022280540225,13027464042932), powerIntervalFromScaled (31497723838619683/25000000000000000:ℚ) (14042574938432,14049761622494)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32588233190019,32770337448177), powerIntervalFromScaled (1440852581/822319104:ℚ) (32838842305947,33023540281986)⟩,⟨powerIntervalFromScaled (1265306779448410971/1000000000000000000:ℚ) (14131071707896,14138437537782), powerIntervalFromScaled (663067326043792781/500000000000000000:ℚ) (15140509784592,15149977018187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28222936451655,28361400972085), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28455243050649,28595952993027)⟩,⟨powerIntervalFromScaled (828777105612010971/1000000000000000000:ℚ) (7585164152819,7588319482519), powerIntervalFromScaled (441687961595842781/500000000000000000:ℚ) (8331870661084,8334159018758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390)⟩,⟨powerIntervalFromScaled (1208925685251410971/1000000000000000000:ℚ) (13215538533628,13221092477174), powerIntervalFromScaled (636249275613992781/500000000000000000:ℚ) (14249255624513,14256862000753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (32838842305947,33023540281986), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33090465903122,33277777266841)⟩,⟨powerIntervalFromScaled (39813854277612253/31250000000000000:ℚ) (14274682415936,14282340738664), powerIntervalFromScaled (166917462777209419/125000000000000000:ℚ) (15295195413557,15304993820632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28455243050649,28595952993027), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28688555936536,28831530118730)⟩,⟨powerIntervalFromScaled (26115106604806003/31250000000000000:ℚ) (7678370016154,7681422950693), powerIntervalFromScaled (111339373425821919/125000000000000000:ℚ) (8433942345015,8436104165891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288)⟩,⟨powerIntervalFromScaled (19077431056713939/15625000000000000:ℚ) (13409235850913,13415165359303), powerIntervalFromScaled (160632495532796919/125000000000000000:ℚ) (14456432637217,14464464256948)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33090465903122,33277777266841), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33343104419964,33533048886912)⟩,⟨powerIntervalFromScaled (1282720171493581819/1000000000000000000:ℚ) (14417769761736,14425721681316), powerIntervalFromScaled (268897042962672539/200000000000000000:ℚ) (15449377127759,15459507980628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28688555936536,28831530118730), powerIntervalFromScaled (33927129719/20557977600:ℚ) (28922875574551,29068132862632)⟩,⟨powerIntervalFromScaled (842529174834981819/1000000000000000000:ℚ) (7771118097797,7774067451925), powerIntervalFromScaled (179598722477072539/200000000000000000:ℚ) (8535566032011,8537600027057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647)⟩,⟨powerIntervalFromScaled (1232956396708281819/1000000000000000000:ℚ) (13603359559144,13609669698009), powerIntervalFromScaled (259518615377372539/200000000000000000:ℚ) (14664092643300,14672554997395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33343104419964,33533048886912), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33596758293507,33789355624859)⟩,⟨powerIntervalFromScaled (258267431623259813/200000000000000000:ℚ) (14560320614339,14568567162430), powerIntervalFromScaled (21149547677078873/15625000000000000:ℚ) (15603041141950,15613505636601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (28922875574551,29068132862632), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29158202428354,29305761736455)⟩,⟨powerIntervalFromScaled (169862854714999813/200000000000000000:ℚ) (7863395720451,7866240368331), powerIntervalFromScaled (14143932226447623/15625000000000000:ℚ) (8636728421472,8638633364881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771)⟩,⟨powerIntervalFromScaled (248985601825659813/200000000000000000:ℚ) (13797896865843,13804592642614), powerIntervalFromScaled (20470277726941373/15625000000000000:ℚ) (14872222448962,14881120968015)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33596758293507,33789355624859), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34107113851966,34305076377522)⟩,⟨powerIntervalFromScaled (1282924125888992689/1000000000000000000:ℚ) (14421138600099,14429097458025), powerIntervalFromScaled (1388434916073682257/1000000000000000000:ℚ) (16197161760396,16208937538749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29158202428354,29305761736455), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29631879630184,29784099912257)⟩,⟨powerIntervalFromScaled (839068539373692689/1000000000000000000:ℚ) (7724187949988,7727189924580), powerIntervalFromScaled (936337269547182257/1000000000000000000:ℚ) (9077306185148,9078628588570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634)⟩,⟨powerIntervalFromScaled (1239900275730692689/1000000000000000000:ℚ) (13716089309473,13722622408327), powerIntervalFromScaled (1351893240084882257/1000000000000000000:ℚ) (15574628630891,15585031262195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34107113851966,34305076377522), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34621536047434,34824943356256)⟩,⟨powerIntervalFromScaled (649766953051463277/500000000000000000:ℚ) (14696334581997,14704864213132), powerIntervalFromScaled (1406514338558413283/1000000000000000000:ℚ) (16508036275530,16520511381185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29631879630184,29784099912257), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30109591220321,30266548706096)⟩,⟨powerIntervalFromScaled (426005241962363277/500000000000000000:ℚ) (7900161101827,7902963577997), powerIntervalFromScaled (950674873542413283/1000000000000000000:ℚ) (9282602614089,9283642497190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028)⟩,⟨powerIntervalFromScaled (631686379510513277/500000000000000000:ℚ) (14099343235713,14106644740490), powerIntervalFromScaled (1377029592635613283/1000000000000000000:ℚ) (16002021780675,16013363175383)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34621536047434,34824943356256), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35140028327282,35348960368938)⟩,⟨powerIntervalFromScaled (1315901686972773587/1000000000000000000:ℚ) (14969141421703,14978244552805), powerIntervalFromScaled (1424353081296943939/1000000000000000000:ℚ) (16816616732357,16829794750532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30109591220321,30266548706096), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30591340852629,30753112151268)⟩,⟨powerIntervalFromScaled (864707204261473587/1000000000000000000:ℚ) (8074029654504,8076629231031), powerIntervalFromScaled (964768259529943939/1000000000000000000:ℚ) (9485830687836,9486584176060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028), powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733)⟩,⟨powerIntervalFromScaled (1286726193082673587/1000000000000000000:ℚ) (14483985660255,14492074173460), powerIntervalFromScaled (1402050782576443939/1000000000000000000:ℚ) (16431110277296,16443411504363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35140028327282,35348960368938), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35662594117601,35877131200207)⟩,⟨powerIntervalFromScaled (20812914457396393/15625000000000000:ℚ) (15239461504797,15249140315089), powerIntervalFromScaled (1441950088509443707/1000000000000000000:ℚ) (17122798589338,17136682510567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30591340852629,30753112151268), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31077132156887,31243794254786)⟩,⟨powerIntervalFromScaled (27411180556502161/31250000000000000:ℚ) (8245701062054,8248094780897), powerIntervalFromScaled (978616393967343707/1000000000000000000:ℚ) (9686891037754,9687354746828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771)⟩,⟨powerIntervalFromScaled (40936243900483411/31250000000000000:ℚ) (14869920954634,14878814626420), powerIntervalFromScaled (1426955940365843707/1000000000000000000:ℚ) (16861794269608,16875075918799)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35662594117601,35877131200207), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36189236823476,36409459611761)⟩,⟨powerIntervalFromScaled (673953747050785967/500000000000000000:ℚ) (15507199303716,15517455432883), powerIntervalFromScaled (729652161385725983/500000000000000000:ℚ) (17426479397583,17441071625551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31077132156887,31243794254786), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31566968739122,31738598997739)⟩,⟨powerIntervalFromScaled (444680649015085967/500000000000000000:ℚ) (8415085289301,8417270627480), powerIntervalFromScaled (496109130684625983/500000000000000000:ℚ) (9885686775436,9885857803380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992)⟩,⟨powerIntervalFromScaled (666536417964335967/500000000000000000:ℚ) (15257055407721,15266771938747), powerIntervalFromScaled (725872106597275983/500000000000000000:ℚ) (17293975804175,17308257988743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36189236823476,36409459611761), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (681771841173687231/500000000000000000:ℚ) (15772261327720,15783095883923), powerIntervalFromScaled (369103691103982281/250000000000000000:ℚ) (17727558751434,17742861110822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31566968739122,31738598997739), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (450658436955987231/500000000000000000:ℚ) (8582094738755,8584069600195), powerIntervalFromScaled (251393215928857281/250000000000000000:ℚ) (10081999341432,10082123422343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (678032271219287231/500000000000000000:ℚ) (15645297148813,15655853793119), powerIntervalFromScaled (369103691103982281/250000000000000000:ℚ) (17727558751434,17742861110822)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T5Pack4Fast.wy smallRowParametersB2T5Pack4Fast.wz smallRowParametersB2T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5623228273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5183212273129/8000000000000:ℚ)):ℝ)*|v|^p+(((29443/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6127074273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4396642273129/8000000000000:ℚ)):ℝ)*|v|^p+(((43379/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB2T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB2T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
