-- Prove2me | solution 1 for Hlawka310.small_row_band_3_packet_11_12_13_14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:28:08.024042+00:00
-- url     : https://prove2.me/submissions/3451ec1a-e12c-4959-b4cd-c054ba2cb349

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

def smallRowParametersB3T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6764123273129/8000000000000:ℚ),(6491619273129/8000000000000:ℚ),(-129059/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (881732690196712221/1000000000000000000:ℚ) (8311387585722,8313682940017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (51477517/151161600:ℚ) (997371322085,1008173123279)⟩,⟨powerIntervalFromScaled (30769721625785313/40000000000000000:ℚ) (6800992515922,6804907970407), powerIntervalFromScaled (864722423211089741/1000000000000000000:ℚ) (8076838118444,8079413979813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1337858351183,1350492975513)⟩,⟨powerIntervalFromScaled (29400442216849313/40000000000000000:ℚ) (6360936221589,6365233973490), powerIntervalFromScaled (831454184631089741/1000000000000000000:ℚ) (7624365955633,7627453980379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762)⟩,⟨powerIntervalFromScaled (27325302855853313/40000000000000000:ℚ) (5712257890714,5717035345249), powerIntervalFromScaled (791291546569489741/1000000000000000000:ℚ) (7089362696326,7093004411497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (997371322085,1008173123279), powerIntervalFromScaled (837540147/2141456000:ℚ) (1341264604139,1353915309112)⟩,⟨powerIntervalFromScaled (399222630752590123/500000000000000000:ℚ) (7183744060444,7187292347285), powerIntervalFromScaled (889718305342527763/1000000000000000000:ℚ) (8422236274311,8424395608349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1337858351183,1350492975513), powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593)⟩,⟨powerIntervalFromScaled (382404954378540123/500000000000000000:ℚ) (6743475600178,6747443495983), powerIntervalFromScaled (855669602432727763/1000000000000000000:ℚ) (7952889205203,7955609218403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762), powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586)⟩,⟨powerIntervalFromScaled (349939556028890123/500000000000000000:ℚ) (5919211966826,5923847752757), powerIntervalFromScaled (803993633375527763/1000000000000000000:ℚ) (7257219633442,7260693905078)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1341264604139,1353915309112), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1533654163762,1547150100984)⟩,⟨powerIntervalFromScaled (416688955685478549/500000000000000000:ℚ) (7650302328396,7653362055102), powerIntervalFromScaled (1757628966928899/2000000000000000:ℚ) (8270997046970,8273341417278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1860699597790,1875378753467)⟩,⟨powerIntervalFromScaled (400277523061328549/500000000000000000:ℚ) (7211655210471,7215175512570), powerIntervalFromScaled (1690637775394299/2000000000000000:ℚ) (7811922589183,7814803041886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573)⟩,⟨powerIntervalFromScaled (364256674206028549/500000000000000000:ℚ) (6278475252535,6282839681407), powerIntervalFromScaled (1561146754452099/2000000000000000:ℚ) (6948703026553,6952480495597)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1533654163762,1547150100984), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1739835272683,1754111350200)⟩,⟨powerIntervalFromScaled (209074476535317389/250000000000000000:ℚ) (7689724473819,7692740937763), powerIntervalFromScaled (880747657379839759/1000000000000000000:ℚ) (8297746840477,8300058781326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1860699597790,1875378753467), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037)⟩,⟨powerIntervalFromScaled (201159161864392389/250000000000000000:ℚ) (7265750327973,7269215934161), powerIntervalFromScaled (848043113977039759/1000000000000000000:ℚ) (7848945751084,7851784430854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631)⟩,⟨powerIntervalFromScaled (181272716574542389/250000000000000000:ℚ) (6235179729152,6239578520786), powerIntervalFromScaled (776171936617239759/1000000000000000000:ℚ) (6891202239554,6895033985863)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1739835272683,1754111350200), powerIntervalFromScaled (159992501/342632960:ℚ) (1959922266434,1974904693807)⟩,⟨powerIntervalFromScaled (835527808881310653/1000000000000000000:ℚ) (7679321292224,7682349202193), powerIntervalFromScaled (439509501565774833/500000000000000000:ℚ) (8273825729414,8276166676530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2260604262222,2276366493239)⟩,⟨powerIntervalFromScaled (805381628938110653/1000000000000000000:ℚ) (7275637799261,7279093343104), powerIntervalFromScaled (423727678248424833/500000000000000000:ℚ) (7840953196277,7843800916066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365)⟩,⟨powerIntervalFromScaled (717936196125510653/1000000000000000000:ℚ) (6144980667104,6149449603808), powerIntervalFromScaled (384030465950074833/500000000000000000:ℚ) (6785640191102,6789569714382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1959922266434,1974904693807), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2194023978924,2209630628098)⟩,⟨powerIntervalFromScaled (207771503507789921/250000000000000000:ℚ) (7619405356866,7622498778928), powerIntervalFromScaled (873650563715334721/1000000000000000000:ℚ) (8199678120284,8202108320740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2260604262222,2276366493239), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233)⟩,⟨powerIntervalFromScaled (200703116279414921/250000000000000000:ℚ) (7241557737984,7245047879966), powerIntervalFromScaled (843582364136534721/1000000000000000000:ℚ) (7788351849169,7791258760302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365), powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523)⟩,⟨powerIntervalFromScaled (176767379822164921/250000000000000000:ℚ) (6008790369097,6013361464777), powerIntervalFromScaled (756264513332634721/1000000000000000000:ℚ) (6633046294403,6637112818097)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2194023978924,2209630628098), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2442244285049,2458385018224)⟩,⟨powerIntervalFromScaled (205748494921548941/250000000000000000:ℚ) (7510637123890,7513847673728), powerIntervalFromScaled (864668313203670989/1000000000000000000:ℚ) (8076095440364,8078672173954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233), powerIntervalFromScaled (371798021/685265920:ℚ) (2702206856293,2718780286051)⟩,⟨powerIntervalFromScaled (199238613225873941/250000000000000000:ℚ) (7164042443396,7167610386461), powerIntervalFromScaled (836454524894370989/1000000000000000000:ℚ) (7691840774429,7694854907358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523), powerIntervalFromScaled (649651937/1027898880:ℚ) (3745958295065,3763185567637)⟩,⟨powerIntervalFromScaled (173128481186223941/250000000000000000:ℚ) (5827903045458,5832602689651), powerIntervalFromScaled (740810570024870989/1000000000000000000:ℚ) (6434826293622,6439062943602)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2442244285049,2458385018224), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2704682565111,2721259534127)⟩,⟨powerIntervalFromScaled (811276757132731291/1000000000000000000:ℚ) (7354029837473,7357404895723), powerIntervalFromScaled (34084117726316621/40000000000000000:ℚ) (7904223869839,7906999695433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2702206856293,2718780286051), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567)⟩,⟨powerIntervalFromScaled (787836267688731291/1000000000000000000:ℚ) (7043919091868,7047605124894), powerIntervalFromScaled (33044267441340621/40000000000000000:ℚ) (7552417097354,7555582932181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3745958295065,3763185567637), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294)⟩,⟨powerIntervalFromScaled (674295958616031291/1000000000000000000:ℚ) (5604007469168,5608854594616), powerIntervalFromScaled (28869261686252621/40000000000000000:ℚ) (6192776373704,6197208385318)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2704682565111,2721259534127), powerIntervalFromScaled (762384863/1284873600:ℚ) (3272590447060,3289716853250)⟩,⟨powerIntervalFromScaled (191706566123613359/250000000000000000:ℚ) (6769617114418,6773561265910), powerIntervalFromScaled (211013001205877397/250000000000000000:ℚ) (7794724282006,7797624050488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597)⟩,⟨powerIntervalFromScaled (187423112514938359/250000000000000000:ℚ) (6548514990931,6552655161516), powerIntervalFromScaled (205160081149902397/250000000000000000:ℚ) (7479094641117,7482338719780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248)⟩,⟨powerIntervalFromScaled (154184456398663359/250000000000000000:ℚ) (4915370504667,4920585093412), powerIntervalFromScaled (176781646123827397/250000000000000000:ℚ) (6009503007616,6014073580627)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3272590447060,3289716853250), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (400215477647112769/500000000000000000:ℚ) (7210012608383,7213534561883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (391652130080662769/500000000000000000:ℚ) (6984456162107,6988199524147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (325141102138362769/500000000000000000:ℚ) (5313201271281,5318219940442)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610)⟩,⟨powerIntervalFromScaled (334892171239/1000000000000:ℚ) (2003806112822,2008620929110), powerIntervalFromScaled (182062388954851059/250000000000000000:ℚ) (6275134786312,6279501882338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279)⟩,⟨powerIntervalFromScaled (3878297834721/10000000000000:ℚ) (2486079089708,2491250504788), powerIntervalFromScaled (182062388954851059/250000000000000000:ℚ) (6275134786312,6279501882338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329)⟩,⟨powerIntervalFromScaled (1035019581671/10000000000000:ℚ) (356847866472,358627970157), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (23735422417782687/40000000000000000:ℚ) (4644322909645,4649643674403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990)⟩,⟨powerIntervalFromScaled (94339040242265279/1000000000000000000:ℚ) (311405256327,313022323274), powerIntervalFromScaled (25860209682698687/40000000000000000:ℚ) (5267914784544,5272958062630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14449839324654687/40000000000000000:ℚ) (2239746227689,2244754893303)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (453519761/377904000:ℚ) (14747804334934,14774728677995)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (79860642346448927/250000000000000000:ℚ) (1869447826906,1874133986055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678)⟩,⟨powerIntervalFromScaled (88228846096887779/1000000000000000000:ℚ) (282222803300,283730009057), powerIntervalFromScaled (112783114453023927/250000000000000000:ℚ) (3104599034244,3110025303604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (412096637676212221/1000000000000000000:ℚ) (2717987538835,2723278735892)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14747804334934,14774728677995), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16102830751992,16138887724449)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (160578497399794409/1000000000000000000:ℚ) (680409974087,683145595743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404)⟩,⟨powerIntervalFromScaled (8492175305317101/62500000000000000:ℚ) (532306668559,534642733680), powerIntervalFromScaled (341612944005294409/1000000000000000000:ℚ) (2063176323966,2068043646587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458)⟩,⟨powerIntervalFromScaled (155372836224505591/1000000000000000000:ℚ) (648244718731,650898075908), powerIntervalFromScaled (25408483020020399/62500000000000000:ℚ) (2664262374361,2669528548990)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16102830751992,16138887724449), powerIntervalFromScaled (32788299559/25697472000:ℚ) (16804078026415,16845075985588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37746101371634589/500000000000000000:ℚ) (224437576564,225713369144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886)⟩,⟨powerIntervalFromScaled (172955017442091077/1000000000000000000:ℚ) (758848899893,761775793124), powerIntervalFromScaled (141867319423884589/500000000000000000:ℚ) (1570593155566,1574939690445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865)⟩,⟨powerIntervalFromScaled (127425983897065411/500000000000000000:ℚ) (1341374231297,1345403252235), powerIntervalFromScaled (391178136855808923/1000000000000000000:ℚ) (2517683503785,2522873080344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (32788299559/25697472000:ℚ) (16804078026415,16845075985588), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9100553912119063/125000000000000000:ℚ) (212794110725,214020738158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547)⟩,⟨powerIntervalFromScaled (20751706666405937/125000000000000000:ℚ) (714519587290,717339961277), powerIntervalFromScaled (56161673816849689/200000000000000000:ℚ) (1546847956754,1551164056572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693)⟩,⟨powerIntervalFromScaled (55848988498990311/200000000000000000:ℚ) (1534208998570,1538508676912), powerIntervalFromScaled (52537135285419063/125000000000000000:ℚ) (2797836160836,2803161625819)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829), powerIntervalFromScaled (34087603433/25697472000:ℚ) (18254247019499,18305895711046)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46807042444953021/500000000000000000:ℚ) (307895109500,309499186826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956)⟩,⟨powerIntervalFromScaled (80228324809546979/500000000000000000:ℚ) (679651417011,682385125250), powerIntervalFromScaled (34909419998628093/125000000000000000:ℚ) (1534454581672,1538754580572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318)⟩,⟨powerIntervalFromScaled (37836284054159407/125000000000000000:ℚ) (1727172726082,1731706878931), powerIntervalFromScaled (224243888358553021/500000000000000000:ℚ) (3077891068594,3083310428322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (34087603433/25697472000:ℚ) (18254247019499,18305895711046), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19003249162080,19060615193646)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1134653015829551/10000000000000000:ℚ) (408448038162,410402787232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193)⟩,⟨powerIntervalFromScaled (1562964104623449/10000000000000000:ℚ) (653915010146,656583039568), powerIntervalFromScaled (4361663753549671/15625000000000000:ℚ) (1533414125420,1537712765815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467)⟩,⟨powerIntervalFromScaled (10161816688447533/31250000000000000:ℚ) (1918979423605,1923714638936), powerIntervalFromScaled (4757389476650551/10000000000000000:ℚ) (3356592479824,3362067445079)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19003249162080,19060615193646), powerIntervalFromScaled (70124162677/51394944000:ℚ) (19383746908954,19444071238320)⟩,⟨powerIntervalFromScaled (4501263576263689/250000000000000000:ℚ) (27310571628,27552321062), powerIntervalFromScaled (93594847825188921/1000000000000000000:ℚ) (307802139210,309405871679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16626616835005,16666351093528)⟩,⟨powerIntervalFromScaled (184177166654011079/1000000000000000000:ℚ) (832292657779,835387600395), powerIntervalFromScaled (62445257771961311/250000000000000000:ℚ) (1302337412953,1306306777824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724)⟩,⟨powerIntervalFromScaled (94337563742313689/250000000000000000:ℚ) (2387993909486,2393105103275), powerIntervalFromScaled (459575471765588921/1000000000000000000:ℚ) (3190354383205,3195800533407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (70124162677/51394944000:ℚ) (19383746908954,19444071238320), powerIntervalFromScaled (11795635769/8565824000:ℚ) (19768248908966,19831598568438)⟩,⟨powerIntervalFromScaled (1587730302778933/62500000000000000:ℚ) (45292045527,45658469553), powerIntervalFromScaled (25565454771676091/250000000000000000:ℚ) (350582538229,352340705407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16626616835005,16666351093528), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544)⟩,⟨powerIntervalFromScaled (45907651350673909/250000000000000000:ℚ) (828665712127,831752590774), powerIntervalFromScaled (15644332659402317/62500000000000000:ℚ) (1306387066545,1310362700549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577)⟩,⟨powerIntervalFromScaled (24274593776285183/62500000000000000:ℚ) (2491390963255,2496565472557), powerIntervalFromScaled (117988510075151091/250000000000000000:ℚ) (3317423981827,3322893287996)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (19768248908966,19831598568438), powerIntervalFromScaled (71423466551/51394944000:ℚ) (20156759965414,20223202443618)⟩,⟨powerIntervalFromScaled (16277281400918809/500000000000000000:ℚ) (65209005913,65700803938), powerIntervalFromScaled (110682290434567079/1000000000000000000:ℚ) (393811624141,395717884574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17237847358697,17281971304381)⟩,⟨powerIntervalFromScaled (183440823489132921/1000000000000000000:ℚ) (827407515651,830491591343), powerIntervalFromScaled (125596725392331191/500000000000000000:ℚ) (1313173390058,1317159487687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964)⟩,⟨powerIntervalFromScaled (199596605210018809/500000000000000000:ℚ) (2593851964291,2599082889941), powerIntervalFromScaled (484090693269167079/1000000000000000000:ℚ) (3443539046894,3449024146735)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (71423466551/51394944000:ℚ) (20156759965414,20223202443618), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20549284843388,20618888082122)⟩,⟨powerIntervalFromScaled (7891324086009451/200000000000000000:ℚ) (86501021862,87116644292), powerIntervalFromScaled (59427534755725553/500000000000000000:ℚ) (437274069832,439322044051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17237847358697,17281971304381), powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466)⟩,⟨powerIntervalFromScaled (91804591777074447/500000000000000000:ℚ) (828523661195,831610223530), powerIntervalFromScaled (50486928048330549/200000000000000000:ℚ) (1322719349406,1326720076959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964), powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172)⟩,⟨powerIntervalFromScaled (81949656967109451/200000000000000000:ℚ) (2695257794650,2700538600773), powerIntervalFromScaled (247992101908225553/500000000000000000:ℚ) (3568576429341,3574070377559)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20549284843388,20618888082122), powerIntervalFromScaled (57037467/40309760:ℚ) (20945828270420,21018660661549)⟩,⟨powerIntervalFromScaled (11527202615156097/250000000000000000:ℚ) (108755799253,109492375967), powerIntervalFromScaled (126778986982423051/1000000000000000000:ℚ) (480775925522,482959252787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17860797298912,17909500554907)⟩,⟨powerIntervalFromScaled (184137023681776949/1000000000000000000:ℚ) (832026099416,835120450186), powerIntervalFromScaled (63508523362718903/250000000000000000:ℚ) (1335053231051,1339072708812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399)⟩,⟨powerIntervalFromScaled (105014411135906097/250000000000000000:ℚ) (2795494278050,2800818786917), powerIntervalFromScaled (507633368667423051/1000000000000000000:ℚ) (3692417509308,3697913771760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (57037467/40309760:ℚ) (20945828270420,21018660661549), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21346394937111,21422525319514)⟩,⟨powerIntervalFromScaled (1050202107262879/20000000000000000:ℚ) (131649118443,132502950335), powerIntervalFromScaled (134452895693811177/1000000000000000000:ℚ) (524141043983,526453423705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17860797298912,17909500554907), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892)⟩,⟨powerIntervalFromScaled (185025658268388823/1000000000000000000:ℚ) (837933209585,841040646171), powerIntervalFromScaled (5119859835753121/20000000000000000:ℚ) (1350208636528,1354250920701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290)⟩,⟨powerIntervalFromScaled (8602404613512879/20000000000000000:ℚ) (2894451886660,2899814273061), powerIntervalFromScaled (519037007271411177/1000000000000000000:ℚ) (3814947951279,3820440398763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21346394937111,21422525319514), powerIntervalFromScaled (74022074299/51394944000:ℚ) (21750989497745,21830487154313)⟩,⟨powerIntervalFromScaled (916554635055859/15625000000000000:ℚ) (154914980761,155881830304), powerIntervalFromScaled (141875669876233171/1000000000000000000:ℚ) (567208371084,569643593170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18495492076861,18548966667063)⟩,⟨powerIntervalFromScaled (186276378848766829/1000000000000000000:ℚ) (846269834112,849395632618), powerIntervalFromScaled (8072265506316407/31250000000000000:ℚ) (1368224455675,1372293520057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467)⟩,⟨powerIntervalFromScaled (3436992217995117/7812500000000000:ℚ) (2992025480303,2997420265486), powerIntervalFromScaled (530193960991633171/1000000000000000000:ℚ) (3936057484261,3941540385989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (74022074299/51394944000:ℚ) (21750989497745,21830487154313), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22159616570891,22242551225566)⟩,⟨powerIntervalFromScaled (2017374818040801/31250000000000000:ℚ) (178328743746,179404019455), powerIntervalFromScaled (149046204389403821/1000000000000000000:ℚ) (609829847982,612381814995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18495492076861,18548966667063), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896)⟩,⟨powerIntervalFromScaled (187890454877596179/1000000000000000000:ℚ) (857067277070,860216675134), powerIntervalFromScaled (8156054622221699/31250000000000000:ℚ) (1389144819531,1393244536918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049)⟩,⟨powerIntervalFromScaled (14046904492515801/31250000000000000:ℚ) (3088114073658,3093536118905), powerIntervalFromScaled (541103092337703821/1000000000000000000:ℚ) (4055639703879,4061107720668)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22159616570891,22242551225566), powerIntervalFromScaled (75321378173/51394944000:ℚ) (22572280739986,22658722554845)⟩,⟨powerIntervalFromScaled (350993127887527/5000000000000000:ℚ) (201696725764,202875605192), powerIntervalFromScaled (155963414004235229/1000000000000000000:ℚ) (651868757228,654531500360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896), powerIntervalFromScaled (371798021/274106368:ℚ) (19141956750757,19200397070060)⟩,⟨powerIntervalFromScaled (189869134474264771/1000000000000000000:ℚ) (870363267745,873541446996), powerIntervalFromScaled (1320189345280973/5000000000000000:ℚ) (1413019034134,1417153157456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049), powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155)⟩,⟨powerIntervalFromScaled (2294085239989527/5000000000000000:ℚ) (3182620627810,3188065127690), powerIntervalFromScaled (551763284235235229/1000000000000000000:ℚ) (4173591893665,4179040070879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (22572280739986,22658722554845), powerIntervalFromScaled (7597103011/5139494400:ℚ) (22988986553903,23079006126291)⟩,⟨powerIntervalFromScaled (75586435593613659/1000000000000000000:ℚ) (224849377893,226126892460), powerIntervalFromScaled (4065655818065739/25000000000000000:ℚ) (693198398472,695966088767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19141956750757,19200397070060), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775)⟩,⟨powerIntervalFromScaled (4805341128224261/25000000000000000:ℚ) (886201890874,889413958976), powerIntervalFromScaled (267445963329286341/1000000000000000000:ℚ) (1439901496641,1444073639810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396)⟩,⟨powerIntervalFromScaled (467882331971113659/1000000000000000000:ℚ) (3275451863054,3280914338396), powerIntervalFromScaled (14054335983328239/25000000000000000:ℚ) (4289814863314,4295238623596)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (22988986553903,23079006126291), powerIntervalFromScaled (152591712157/102789888000:ℚ) (23198856489879,23290691550283)⟩,⟨powerIntervalFromScaled (49535164082199891/500000000000000000:ℚ) (334622871022,336324394246), powerIntervalFromScaled (147762079437204643/1000000000000000000:ℚ) (602124731586,604655933073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19634544125640,19696837723394)⟩,⟨powerIntervalFromScaled (211623303251695357/1000000000000000000:ℚ) (1020767018798,1024250632825), powerIntervalFromScaled (126433636971600109/500000000000000000:ℚ) (1326051913194,1330057723863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27177051952242,27304916529488)⟩,⟨powerIntervalFromScaled (247523835341149891/500000000000000000:ℚ) (3558678999499,3564172488768), powerIntervalFromScaled (549184577357704643/1000000000000000000:ℚ) (4144960216987,4150413672813)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (152591712157/102789888000:ℚ) (23198856489879,23290691550283), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23409738527509,23503406887209)⟩,⟨powerIntervalFromScaled (101705479137390817/1000000000000000000:ℚ) (347783387852,349531700455), powerIntervalFromScaled (150766605317015737/1000000000000000000:ℚ) (620201667001,622781356597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19634544125640,19696837723394), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19800216026774,19863818812160)⟩,⟨powerIntervalFromScaled (213192202187884263/1000000000000000000:ℚ) (1031906808662,1035411661542), powerIntervalFromScaled (254725757286509183/1000000000000000000:ℚ) (1340398182072,1344425732326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27177051952242,27304916529488), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358)⟩,⟨powerIntervalFromScaled (499525025373690817/1000000000000000000:ℚ) (3606075646924,3611570963156), powerIntervalFromScaled (554065471531915737/1000000000000000000:ℚ) (4199206483978,4204649690285)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23409738527509,23503406887209), powerIntervalFromScaled (153891016031/102789888000:ℚ) (23621633225925,23717152749825)⟩,⟨powerIntervalFromScaled (104276515305321807/1000000000000000000:ℚ) (360778965459,362572748595), powerIntervalFromScaled (76853412947535753/500000000000000000:ℚ) (638056231417,640683038242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19800216026774,19863818812160), powerIntervalFromScaled (1115394063/806195200:ℚ) (19966626614946,20031551028783)⟩,⟨powerIntervalFromScaled (107426673104564247/500000000000000000:ℚ) (1043743592503,1047270816037), powerIntervalFromScaled (256675734768178193/1000000000000000000:ℚ) (1355503642656,1359553834846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358), powerIntervalFromScaled (649651937/403097600:ℚ) (27636702199611,27768915826903)⟩,⟨powerIntervalFromScaled (503939247656321807/1000000000000000000:ℚ) (3652999651853,3658495860561), powerIntervalFromScaled (279441566801435753/500000000000000000:ℚ) (4252970461858,4258402477620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (153891016031/102789888000:ℚ) (23621633225925,23717152749825), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23834541142203,23931929748652)⟩,⟨powerIntervalFromScaled (53391661296137231/500000000000000000:ℚ) (373595600963,375433541396), powerIntervalFromScaled (78291307711262801/500000000000000000:ℚ) (655675367238,658347936698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (19966626614946,20031551028783), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (108303440392687199/500000000000000000:ℚ) (1056285419987,1059836127618), powerIntervalFromScaled (129358669252812769/500000000000000000:ℚ) (1371376717319,1375450430892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27636702199611,27768915826903), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (254145109980437231/500000000000000000:ℚ) (3699440535646,3704936741543), powerIntervalFromScaled (281818717032462801/500000000000000000:ℚ) (4306241087997,4311661015291)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (862159252696812221/1000000000000000000:ℚ) (8041681715005,8044298753132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2319110246927,2335001601091)⟩,⟨powerIntervalFromScaled (25462407714537313/40000000000000000:ℚ) (5149266083995,5154371068744), powerIntervalFromScaled (744085102046689741/1000000000000000000:ℚ) (6476666486216,6480867975096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1337858351183,1350492975513)⟩,⟨powerIntervalFromScaled (29400442216849313/40000000000000000:ℚ) (6360936221589,6365233973490), powerIntervalFromScaled (831454184631089741/1000000000000000000:ℚ) (7624365955633,7627453980379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762)⟩,⟨powerIntervalFromScaled (27325302855853313/40000000000000000:ℚ) (5712257890714,5717035345249), powerIntervalFromScaled (791291546569489741/1000000000000000000:ℚ) (7089362696326,7093004411497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2319110246927,2335001601091), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2766511982842,2783173928262)⟩,⟨powerIntervalFromScaled (327759699795090123/500000000000000000:ℚ) (5376200759066,5381184237096), powerIntervalFromScaled (757544412858327763/1000000000000000000:ℚ) (6649548894188,6653600852071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1337858351183,1350492975513), powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593)⟩,⟨powerIntervalFromScaled (382404954378540123/500000000000000000:ℚ) (6743475600178,6747443495983), powerIntervalFromScaled (855669602432727763/1000000000000000000:ℚ) (7952889205203,7955609218403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762), powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586)⟩,⟨powerIntervalFromScaled (349939556028890123/500000000000000000:ℚ) (5919211966826,5923847752757), powerIntervalFromScaled (803993633375527763/1000000000000000000:ℚ) (7257219633442,7260693905078)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2766511982842,2783173928262), powerIntervalFromScaled (1172335571/2055797760:ℚ) (3006028720334,3022960066009)⟩,⟨powerIntervalFromScaled (342898457434228549/500000000000000000:ℚ) (5745026266499,5749782024869), powerIntervalFromScaled (1472579491188299/2000000000000000:ℚ) (6377204234062,6381488642853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1860699597790,1875378753467)⟩,⟨powerIntervalFromScaled (400277523061328549/500000000000000000:ℚ) (7211655210471,7215175512570), powerIntervalFromScaled (1690637775394299/2000000000000000:ℚ) (7811922589183,7814803041886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573)⟩,⟨powerIntervalFromScaled (364256674206028549/500000000000000000:ℚ) (6278475252535,6282839681407), powerIntervalFromScaled (1561146754452099/2000000000000000:ℚ) (6948703026553,6952480495597)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (3006028720334,3022960066009), powerIntervalFromScaled (894817157/1511616000:ℚ) (3256166770457,3273284181611)⟩,⟨powerIntervalFromScaled (171095155750042389/250000000000000000:ℚ) (5727600041362,5732367372571), powerIntervalFromScaled (733510201722639759/1000000000000000000:ℚ) (6341858699375,6346172019683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1860699597790,1875378753467), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037)⟩,⟨powerIntervalFromScaled (201159161864392389/250000000000000000:ℚ) (7265750327973,7269215934161), powerIntervalFromScaled (848043113977039759/1000000000000000000:ℚ) (7848945751084,7851784430854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631)⟩,⟨powerIntervalFromScaled (181272716574542389/250000000000000000:ℚ) (6235179729152,6239578520786), powerIntervalFromScaled (776171936617239759/1000000000000000000:ℚ) (6891202239554,6895033985863)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3256166770457,3273284181611), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3516981829960,3534197578223)⟩,⟨powerIntervalFromScaled (679598520439710653/1000000000000000000:ℚ) (5668885621244,5673691361316), powerIntervalFromScaled (363692926677074833/500000000000000000:ℚ) (6264201498712,6268577305731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2260604262222,2276366493239)⟩,⟨powerIntervalFromScaled (805381628938110653/1000000000000000000:ℚ) (7275637799261,7279093343104), powerIntervalFromScaled (423727678248424833/500000000000000000:ℚ) (7840953196277,7843800916066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365)⟩,⟨powerIntervalFromScaled (717936196125510653/1000000000000000000:ℚ) (6144980667104,6149449603808), powerIntervalFromScaled (384030465950074833/500000000000000000:ℚ) (6785640191102,6789569714382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3516981829960,3534197578223), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3788527865653,3805749947288)⟩,⟨powerIntervalFromScaled (167868520528039921/250000000000000000:ℚ) (5569578523809,5574447156950), powerIntervalFromScaled (717944607362734721/1000000000000000000:ℚ) (6145086460969,6149555316551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2260604262222,2276366493239), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233)⟩,⟨powerIntervalFromScaled (200703116279414921/250000000000000000:ℚ) (7241557737984,7245047879966), powerIntervalFromScaled (843582364136534721/1000000000000000000:ℚ) (7788351849169,7791258760302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365), powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523)⟩,⟨powerIntervalFromScaled (176767379822164921/250000000000000000:ℚ) (6008790369097,6013361464777), powerIntervalFromScaled (756264513332634721/1000000000000000000:ℚ) (6633046294403,6637112818097)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3788527865653,3805749947288), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4070857226607,4087989473606)⟩,⟨powerIntervalFromScaled (165008383536998941/250000000000000000:ℚ) (5430692387720,5435644538136), powerIntervalFromScaled (705217924530770989/1000000000000000000:ℚ) (5985682045519,5990270021067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233), powerIntervalFromScaled (371798021/685265920:ℚ) (2702206856293,2718780286051)⟩,⟨powerIntervalFromScaled (199238613225873941/250000000000000000:ℚ) (7164042443396,7167610386461), powerIntervalFromScaled (836454524894370989/1000000000000000000:ℚ) (7691840774429,7694854907358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523), powerIntervalFromScaled (649651937/1027898880:ℚ) (3745958295065,3763185567637)⟩,⟨powerIntervalFromScaled (173128481186223941/250000000000000000:ℚ) (5827903045458,5832602689651), powerIntervalFromScaled (740810570024870989/1000000000000000000:ℚ) (6434826293622,6439062943602)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4070857226607,4087989473606), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4364020745528,4380962930249)⟩,⟨powerIntervalFromScaled (645306417520531291/1000000000000000000:ℚ) (5253566568535,5258617522575), powerIntervalFromScaled (27569665960084621/40000000000000000:ℚ) (5787481208860,5792208443076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2702206856293,2718780286051), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567)⟩,⟨powerIntervalFromScaled (787836267688731291/1000000000000000000:ℚ) (7043919091868,7047605124894), powerIntervalFromScaled (33044267441340621/40000000000000000:ℚ) (7552417097354,7555582932181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3745958295065,3763185567637), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294)⟩,⟨powerIntervalFromScaled (674295958616031291/1000000000000000000:ℚ) (5604007469168,5608854594616), powerIntervalFromScaled (28869261686252621/40000000000000000:ℚ) (6192776373704,6197208385318)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4364020745528,4380962930249), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4983046549567,4999292176519)⟩,⟨powerIntervalFromScaled (148967183041888359/250000000000000000:ℚ) (4672910860108,4678221516640), powerIntervalFromScaled (169529546695452397/250000000000000000:ℚ) (5650749374772,5655566795948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597)⟩,⟨powerIntervalFromScaled (187423112514938359/250000000000000000:ℚ) (6548514990931,6552655161516), powerIntervalFromScaled (205160081149902397/250000000000000000:ℚ) (7479094641117,7482338719780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248)⟩,⟨powerIntervalFromScaled (154184456398663359/250000000000000000:ℚ) (4915370504667,4920585093412), powerIntervalFromScaled (176781646123827397/250000000000000000:ℚ) (6009503007616,6014073580627)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4983046549567,4999292176519), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (314692672521762769/500000000000000000:ℚ) (5064205103856,5069351821626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (391652130080662769/500000000000000000:ℚ) (6984456162107,6988199524147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (325141102138362769/500000000000000000:ℚ) (5313201271281,5318219940442)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9631413519054,9633103894714)⟩,⟨powerIntervalFromScaled (821898052643/5000000000000:ℚ) (704208792835,707003809997), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279)⟩,⟨powerIntervalFromScaled (3878297834721/10000000000000:ℚ) (2486079089708,2491250504788), powerIntervalFromScaled (182062388954851059/250000000000000000:ℚ) (6275134786312,6279501882338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329)⟩,⟨powerIntervalFromScaled (1035019581671/10000000000000:ℚ) (356847866472,358627970157), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9631413519054,9633103894714), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16887131804882687/40000000000000000:ℚ) (2816257630631,2821590514612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990)⟩,⟨powerIntervalFromScaled (94339040242265279/1000000000000000000:ℚ) (311405256327,313022323274), powerIntervalFromScaled (25860209682698687/40000000000000000:ℚ) (5267914784544,5272958062630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14449839324654687/40000000000000000:ℚ) (2239746227689,2244754893303)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15894540333113,15929157224938)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (209375653429112221/1000000000000000000:ℚ) (1004875319214,1008328319268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678)⟩,⟨powerIntervalFromScaled (88228846096887779/1000000000000000000:ℚ) (282222803300,283730009057), powerIntervalFromScaled (112783114453023927/250000000000000000:ℚ) (3104599034244,3110025303604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (412096637676212221/1000000000000000000:ℚ) (2717987538835,2723278735892)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15894540333113,15929157224938), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17100076517168,17143201952379)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10886163763276649/62500000000000000:ℚ) (766751082769,769696550522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404)⟩,⟨powerIntervalFromScaled (8492175305317101/62500000000000000:ℚ) (532306668559,534642733680), powerIntervalFromScaled (341612944005294409/1000000000000000000:ℚ) (2063176323966,2068043646587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458)⟩,⟨powerIntervalFromScaled (155372836224505591/1000000000000000000:ℚ) (648244718731,650898075908), powerIntervalFromScaled (25408483020020399/62500000000000000:ℚ) (2664262374361,2669528548990)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17100076517168,17143201952379), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17720402185699,17768064296217)⟩,⟨powerIntervalFromScaled (12116186887165411/500000000000000000:ℚ) (42256780886,42603060605), powerIntervalFromScaled (143346141691008923/1000000000000000000:ℚ) (575868205122,578327524303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886)⟩,⟨powerIntervalFromScaled (172955017442091077/1000000000000000000:ℚ) (758848899893,761775793124), powerIntervalFromScaled (141867319423884589/500000000000000000:ℚ) (1570593155566,1574939690445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865)⟩,⟨powerIntervalFromScaled (127425983897065411/500000000000000000:ℚ) (1341374231297,1345403252235), powerIntervalFromScaled (391178136855808923/1000000000000000000:ℚ) (2517683503785,2522873080344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17720402185699,17768064296217), powerIntervalFromScaled (100510561/75580800:ℚ) (18352467036255,18404857311456)⟩,⟨powerIntervalFromScaled (6661880713690311/200000000000000000:ℚ) (67442905607,67948134367), powerIntervalFromScaled (19568805444956563/125000000000000000:ℚ) (655477412764,658149472044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547)⟩,⟨powerIntervalFromScaled (20751706666405937/125000000000000000:ℚ) (714519587290,717339961277), powerIntervalFromScaled (56161673816849689/200000000000000000:ℚ) (1546847956754,1551164056572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693)⟩,⟨powerIntervalFromScaled (55848988498990311/200000000000000000:ℚ) (1534208998570,1538508676912), powerIntervalFromScaled (52537135285419063/125000000000000000:ℚ) (2797836160836,2803161625819)⟩⟩])))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18352467036255,18404857311456), powerIntervalFromScaled (69462575543/51394944000:ℚ) (18996296207293,19053608514134)⟩,⟨powerIntervalFromScaled (5125883775259407/125000000000000000:ℚ) (91541645408,92185346424), powerIntervalFromScaled (84192682599353021/500000000000000000:ℚ) (729569963272,732426951026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956)⟩,⟨powerIntervalFromScaled (80228324809546979/500000000000000000:ℚ) (679651417011,682385125250), powerIntervalFromScaled (34909419998628093/125000000000000000:ℚ) (1534454581672,1538754580572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318)⟩,⟨powerIntervalFromScaled (37836284054159407/125000000000000000:ℚ) (1727172726082,1731706878931), powerIntervalFromScaled (224243888358553021/500000000000000000:ℚ) (3077891068594,3083310428322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (18996296207293,19053608514134), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19651914482825,19714345036750)⟩,⟨powerIntervalFromScaled (1478571821991283/31250000000000000:ℚ) (112959590573,113718199650), powerIntervalFromScaled (1788382858933551/10000000000000000:ℚ) (797081971421,800097612824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193)⟩,⟨powerIntervalFromScaled (1562964104623449/10000000000000000:ℚ) (653915010146,656583039568), powerIntervalFromScaled (4361663753549671/15625000000000000:ℚ) (1533414125420,1537712765815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467)⟩,⟨powerIntervalFromScaled (10161816688447533/31250000000000000:ℚ) (1918979423605,1923714638936), powerIntervalFromScaled (4757389476650551/10000000000000000:ℚ) (3356592479824,3362067445079)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19651914482825,19714345036750), powerIntervalFromScaled (5690853331/4111595520:ℚ) (19984152185473,20049216169877)⟩,⟨powerIntervalFromScaled (20717896594888689/250000000000000000:ℚ) (257403755516,258813981031), powerIntervalFromScaled (154109340980888921/1000000000000000000:ℚ) (640513086053,643146317372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16626616835005,16666351093528)⟩,⟨powerIntervalFromScaled (184177166654011079/1000000000000000000:ℚ) (832292657779,835387600395), powerIntervalFromScaled (62445257771961311/250000000000000000:ℚ) (1302337412953,1306306777824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724)⟩,⟨powerIntervalFromScaled (94337563742313689/250000000000000000:ℚ) (2387993909486,2393105103275), powerIntervalFromScaled (459575471765588921/1000000000000000000:ℚ) (3190354383205,3195800533407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (19984152185473,20049216169877), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20319346302989,20387093639640)⟩,⟨powerIntervalFromScaled (5340263281022683/62500000000000000:ℚ) (269231090805,270687958773), powerIntervalFromScaled (39452831551726091/250000000000000000:ℚ) (663249935294,665941959423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16626616835005,16666351093528), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544)⟩,⟨powerIntervalFromScaled (45907651350673909/250000000000000000:ℚ) (828665712127,831752590774), powerIntervalFromScaled (15644332659402317/62500000000000000:ℚ) (1306387066545,1310362700549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577)⟩,⟨powerIntervalFromScaled (24274593776285183/62500000000000000:ℚ) (2491390963255,2496565472557), powerIntervalFromScaled (117988510075151091/250000000000000000:ℚ) (3317423981827,3322893287996)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20319346302989,20387093639640), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20657499838317,20727980734714)⟩,⟨powerIntervalFromScaled (43832151102068809/500000000000000000:ℚ) (279573141793,281070155289), powerIntervalFromScaled (161160119544167079/1000000000000000000:ℚ) (684034555113,686779302118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17237847358697,17281971304381)⟩,⟨powerIntervalFromScaled (183440823489132921/1000000000000000000:ℚ) (827407515651,830491591343), powerIntervalFromScaled (125596725392331191/500000000000000000:ℚ) (1313173390058,1317159487687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964)⟩,⟨powerIntervalFromScaled (199596605210018809/500000000000000000:ℚ) (2593851964291,2599082889941), powerIntervalFromScaled (484090693269167079/1000000000000000000:ℚ) (3443539046894,3449024146735)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20657499838317,20727980734714), powerIntervalFromScaled (18202189433/12848736000:ℚ) (20998615774144,21071880721847)⟩,⟨powerIntervalFromScaled (17906121544069451/200000000000000000:ℚ) (288362902359,289893584078), powerIntervalFromScaled (82077166741975553/500000000000000000:ℚ) (702791056732,705582569730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17237847358697,17281971304381), powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466)⟩,⟨powerIntervalFromScaled (91804591777074447/500000000000000000:ℚ) (828523661195,831610223530), powerIntervalFromScaled (50486928048330549/200000000000000000:ℚ) (1322719349406,1326720076959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964), powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172)⟩,⟨powerIntervalFromScaled (81949656967109451/200000000000000000:ℚ) (2695257794650,2700538600773), powerIntervalFromScaled (247992101908225553/500000000000000000:ℚ) (3568576429341,3574070377559)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (20998615774144,21071880721847), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21342697073195,21418796846169)⟩,⟨powerIntervalFromScaled (22760475884056097/250000000000000000:ℚ) (295544060214,297101949962), powerIntervalFromScaled (166792605444423051/1000000000000000000:ℚ) (719451592336,722284016427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17860797298912,17909500554907)⟩,⟨powerIntervalFromScaled (184137023681776949/1000000000000000000:ℚ) (832026099416,835120450186), powerIntervalFromScaled (63508523362718903/250000000000000000:ℚ) (1335053231051,1339072708812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399)⟩,⟨powerIntervalFromScaled (105014411135906097/250000000000000000:ℚ) (2795494278050,2800818786917), powerIntervalFromScaled (507633368667423051/1000000000000000000:ℚ) (3692417509308,3697913771760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21342697073195,21418796846169), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21689746678516,21768732331506)⟩,⟨powerIntervalFromScaled (1843939712812879/20000000000000000:ℚ) (301070521519,302649171574), powerIntervalFromScaled (169073596893011177/1000000000000000000:ℚ) (733956059822,736823629974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17860797298912,17909500554907), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892)⟩,⟨powerIntervalFromScaled (185025658268388823/1000000000000000000:ℚ) (837933209585,841040646171), powerIntervalFromScaled (5119859835753121/20000000000000000:ℚ) (1350208636528,1354250920701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290)⟩,⟨powerIntervalFromScaled (8602404613512879/20000000000000000:ℚ) (2894451886660,2899814273061), powerIntervalFromScaled (519037007271411177/1000000000000000000:ℚ) (3814947951279,3820440398763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21689746678516,21768732331506), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22039767513753,22121690380676)⟩,⟨powerIntervalFromScaled (2906083462002343/31250000000000000:ℚ) (304906070702,306499039569), powerIntervalFromScaled (170995992512533171/1000000000000000000:ℚ) (746251867671,749148895725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18495492076861,18548966667063)⟩,⟨powerIntervalFromScaled (186276378848766829/1000000000000000000:ℚ) (846269834112,849395632618), powerIntervalFromScaled (8072265506316407/31250000000000000:ℚ) (1368224455675,1372293520057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467)⟩,⟨powerIntervalFromScaled (3436992217995117/7812500000000000:ℚ) (2992025480303,2997420265486), powerIntervalFromScaled (530193960991633171/1000000000000000000:ℚ) (3936057484261,3941540385989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22039767513753,22121690380676), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22392762483425,22477674175784)⟩,⟨powerIntervalFromScaled (2919806118065801/31250000000000000:ℚ) (307024147155,308624992146), powerIntervalFromScaled (172558499411203821/1000000000000000000:ℚ) (756293752626,759214613557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18495492076861,18548966667063), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896)⟩,⟨powerIntervalFromScaled (187890454877596179/1000000000000000000:ℚ) (857067277070,860216675134), powerIntervalFromScaled (8156054622221699/31250000000000000:ℚ) (1389144819531,1393244536918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049)⟩,⟨powerIntervalFromScaled (14046904492515801/31250000000000000:ℚ) (3088114073658,3093536118905), powerIntervalFromScaled (541103092337703821/1000000000000000000:ℚ) (4055639703879,4061107720668)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22392762483425,22477674175784), powerIntervalFromScaled (60254715499/41115955200:ℚ) (22570376171172,22656801716879)⟩,⟨powerIntervalFromScaled (22241096657461667/200000000000000000:ℚ) (396550158302,398465552233), powerIntervalFromScaled (155771330207635229/1000000000000000000:ℚ) (650689340466,653349032326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896), powerIntervalFromScaled (92577707229/68526592000:ℚ) (18979235797503,19036416331440)⟩,⟨powerIntervalFromScaled (206267208336264771/1000000000000000000:ℚ) (983029227723,986439528328), powerIntervalFromScaled (49269120519958333/200000000000000000:ℚ) (1276101157769,1280029448407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26270010344118,26389401499368)⟩,⟨powerIntervalFromScaled (95301862890861667/200000000000000000:ℚ) (3364582671553,3370058707165), powerIntervalFromScaled (529031308456535229/1000000000000000000:ℚ) (3923380450978,3928864615569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (60254715499/41115955200:ℚ) (22570376171172,22656801716879), powerIntervalFromScaled (151194485779/102789888000:ℚ) (22748734473192,22836686878508)⟩,⟨powerIntervalFromScaled (556372928028027/5000000000000000:ℚ) (396912311742,398828911394), powerIntervalFromScaled (156160375944451373/1000000000000000000:ℚ) (653078834711,655744705117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (18979235797503,19036416331440), powerIntervalFromScaled (371798021/274106368:ℚ) (19141956750757,19200397070060)⟩,⟨powerIntervalFromScaled (207468604900348627/1000000000000000000:ℚ) (991454426030,994881279331), powerIntervalFromScaled (1239197258806473/5000000000000000:ℚ) (1287488670643,1291434887133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26270010344118,26389401499368), powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155)⟩,⟨powerIntervalFromScaled (2406190014501027/5000000000000000:ℚ) (3413761025191,3419243027373), powerIntervalFromScaled (534163813809151373/1000000000000000000:ℚ) (3979441270626,3984919390529)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (22748734473192,22836686878508), powerIntervalFromScaled (303504365621/205579776000:ℚ) (22927837747287,23017330052735)⟩,⟨powerIntervalFromScaled (55626758146830787/500000000000000000:ℚ) (396801879887,398718111929), powerIntervalFromScaled (3911465634175739/25000000000000000:ℚ) (654912557606,657583160616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19141956750757,19200397070060), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19305414868311,19365127269179)⟩,⟨powerIntervalFromScaled (5219041324714261/25000000000000000:ℚ) (1000547987420,1003992586374), powerIntervalFromScaled (124712127974919213/500000000000000000:ℚ) (1299604802644,1303569926617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26721489405530,26845079961227)⟩,⟨powerIntervalFromScaled (242952019675280787/500000000000000000:ℚ) (3462510699875,3467997572525), powerIntervalFromScaled (13480840405405739/25000000000000000:ℚ) (4035066050077,4040537007016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (303504365621/205579776000:ℚ) (22927837747287,23017330052735), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23107686350114,23198731630383)⟩,⟨powerIntervalFromScaled (111142136323713659/1000000000000000000:ℚ) (396218260497,398132549002), powerIntervalFromScaled (19583240684976357/125000000000000000:ℚ) (656188065358,658861955757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19305414868311,19365127269179), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775)⟩,⟨powerIntervalFromScaled (26268312847623643/125000000000000000:ℚ) (1010316525283,1013780049371), powerIntervalFromScaled (251100151573886341/1000000000000000000:ℚ) (1312456721096,1316441716196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26721489405530,26845079961227), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396)⟩,⟨powerIntervalFromScaled (490507302148013659/1000000000000000000:ℚ) (3510820389056,3516311077187), powerIntervalFromScaled (68030072710138857/125000000000000000:ℚ) (4090242919550,4095705640278)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23107686350114,23198731630383), powerIntervalFromScaled (305735153747/205579776000:ℚ) (23288280637193,23380892001042)⟩,⟨powerIntervalFromScaled (55470153892749891/500000000000000000:ℚ) (395161399610,397072165336), powerIntervalFromScaled (156782124513104643/1000000000000000000:ℚ) (656903379194,659579111560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19634544125640,19696837723394)⟩,⟨powerIntervalFromScaled (211623303251695357/1000000000000000000:ℚ) (1020767018798,1024250632825), powerIntervalFromScaled (126433636971600109/500000000000000000:ℚ) (1326051913194,1330057723863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27177051952242,27304916529488)⟩,⟨powerIntervalFromScaled (247523835341149891/500000000000000000:ℚ) (3558678999499,3564172488768), powerIntervalFromScaled (549184577357704643/1000000000000000000:ℚ) (4144960216987,4150413672813)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (305735153747/205579776000:ℚ) (23288280637193,23380892001042), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23469620962910,23563811553076)⟩,⟨powerIntervalFromScaled (110647893868790817/1000000000000000000:ℚ) (393631795639,395537455316), powerIntervalFromScaled (156807071903715737/1000000000000000000:ℚ) (657056986203,659733113962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19634544125640,19696837723394), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19800216026774,19863818812160)⟩,⟨powerIntervalFromScaled (213192202187884263/1000000000000000000:ℚ) (1031906808662,1035411661542), powerIntervalFromScaled (254725757286509183/1000000000000000000:ℚ) (1340398182072,1344425732326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27177051952242,27304916529488), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358)⟩,⟨powerIntervalFromScaled (499525025373690817/1000000000000000000:ℚ) (3606075646924,3611570963156), powerIntervalFromScaled (554065471531915737/1000000000000000000:ℚ) (4199206483978,4204649690285)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23469620962910,23563811553076), powerIntervalFromScaled (307965941873/205579776000:ℚ) (23651707680530,23747490673633)⟩,⟨powerIntervalFromScaled (110264758845421807/1000000000000000000:ℚ) (391630504649,393529470263), powerIntervalFromScaled (78370309137935753/500000000000000000:ℚ) (656647840861,659322915338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19800216026774,19863818812160), powerIntervalFromScaled (1115394063/806195200:ℚ) (19966626614946,20031551028783)⟩,⟨powerIntervalFromScaled (107426673104564247/500000000000000000:ℚ) (1043743592503,1047270816037), powerIntervalFromScaled (256675734768178193/1000000000000000000:ℚ) (1355503642656,1359553834846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358), powerIntervalFromScaled (649651937/403097600:ℚ) (27636702199611,27768915826903)⟩,⟨powerIntervalFromScaled (503939247656321807/1000000000000000000:ℚ) (3652999651853,3658495860561), powerIntervalFromScaled (279441566801435753/500000000000000000:ℚ) (4252970461858,4258402477620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (307965941873/205579776000:ℚ) (23651707680530,23747490673633), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23834541142203,23931929748652)⟩,⟨powerIntervalFromScaled (54895384026387231/500000000000000000:ℚ) (389159146836,391049824927), powerIntervalFromScaled (78291307711262801/500000000000000000:ℚ) (655675367238,658347936698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (19966626614946,20031551028783), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (108303440392687199/500000000000000000:ℚ) (1056285419987,1059836127618), powerIntervalFromScaled (129358669252812769/500000000000000000:ℚ) (1371376717319,1375450430892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27636702199611,27768915826903), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (254145109980437231/500000000000000000:ℚ) (3699440535646,3704936741543), powerIntervalFromScaled (281818717032462801/500000000000000000:ℚ) (4306241087997,4311661015291)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T11Pack4Fast.wy smallRowParametersB3T11Pack4Fast.wz smallRowParametersB3T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7917244273129/8000000000000:ℚ),(6830044273129/8000000000000:ℚ),(-7124/15625:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (881732690196712221/1000000000000000000:ℚ) (8311387585722,8313682940017)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357), powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120)⟩,⟨powerIntervalFromScaled (32212975322421313/40000000000000000:ℚ) (7274877873693,7278334191613), powerIntervalFromScaled (965321310764227763/1000000000000000000:ℚ) (9494576542521,9495311738672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593)⟩,⟨powerIntervalFromScaled (28041338772529313/40000000000000000:ℚ) (5933564015473,5938189572145), powerIntervalFromScaled (885476892559227763/1000000000000000000:ℚ) (8363302603782,8365534526845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (837540147/2141456000:ℚ) (1341264604139,1353915309112)⟩,⟨powerIntervalFromScaled (29386752882453313/40000000000000000:ℚ) (6356584443210,6360885753949), powerIntervalFromScaled (918745131139227763/1000000000000000000:ℚ) (8829085684626,8830727350016)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120), powerIntervalFromScaled (1401204777/4282912000:ℚ) (915359430776,925644096718)⟩,⟨powerIntervalFromScaled (447764255898778549/500000000000000000:ℚ) (8503182326354,8505240957121), powerIntervalFromScaled (970203755696739759/1000000000000000000:ℚ) (9565227924394,9565862714066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037)⟩,⟨powerIntervalFromScaled (390510263882828549/500000000000000000:ℚ) (6954553175184,6958325082167), powerIntervalFromScaled (866491017574839759/1000000000000000000:ℚ) (8101124678891,8103671961421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1341264604139,1353915309112), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1739835272683,1754111350200)⟩,⟨powerIntervalFromScaled (406340893224678549/500000000000000000:ℚ) (7372753161086,7376108811103), powerIntervalFromScaled (899986613342139759/1000000000000000000:ℚ) (8565458731236,8567439102636)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (915359430776,925644096718), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433)⟩,⟨powerIntervalFromScaled (907305330818710653/1000000000000000000:ℚ) (8668010074623,8669860106373), powerIntervalFromScaled (978106847281134721/1000000000000000000:ℚ) (9679943550082,9680413656615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233)⟩,⟨powerIntervalFromScaled (783781666538710653/1000000000000000000:ℚ) (6990712456563,6994449822257), powerIntervalFromScaled (864095616455734721/1000000000000000000:ℚ) (8068236322286,8070822279589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1739835272683,1754111350200), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2194023978924,2209630628098)⟩,⟨powerIntervalFromScaled (812055215452210653/1000000000000000000:ℚ) (7364401640198,7367765956011), powerIntervalFromScaled (895659263090434721/1000000000000000000:ℚ) (8505006758367,8507063106115)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575)⟩,⟨powerIntervalFromScaled (226137566787773941/250000000000000000:ℚ) (8629359809631,8631259178280), powerIntervalFromScaled (38873296741340621/40000000000000000:ℚ) (9588832671098,9589433741126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567)⟩,⟨powerIntervalFromScaled (193316509662973941/250000000000000000:ℚ) (6853323104365,6857190215664), powerIntervalFromScaled (33948447418444621/40000000000000000:ℚ) (7858033605422,7860861991584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2194023978924,2209630628098), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2704682565111,2721259534127)⟩,⟨powerIntervalFromScaled (199176632023973941/250000000000000000:ℚ) (7160767697173,7164338899612), powerIntervalFromScaled (35076998950816621/40000000000000000:ℚ) (8244878128682,8247254039150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348)⟩,⟨powerIntervalFromScaled (221859069046163359/250000000000000000:ℚ) (8390511456434,8392709942845), powerIntervalFromScaled (237906304027202397/250000000000000000:ℚ) (9297283088271,9298294499752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597)⟩,⟨powerIntervalFromScaled (187423112514938359/250000000000000000:ℚ) (6548514990931,6552655161516), powerIntervalFromScaled (205160081149902397/250000000000000000:ℚ) (7479094641117,7482338719780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2704682565111,2721259534127), powerIntervalFromScaled (762384863/1284873600:ℚ) (3272590447060,3289716853250)⟩,⟨powerIntervalFromScaled (191706566123613359/250000000000000000:ℚ) (6769617114418,6773561265910), powerIntervalFromScaled (211013001205877397/250000000000000000:ℚ) (7794724282006,7797624050488)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (460428507702462769/500000000000000000:ℚ) (8858925058991,8860527640938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (391652130080662769/500000000000000000:ℚ) (6984456162107,6988199524147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3272590447060,3289716853250), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (400215477647112769/500000000000000000:ℚ) (7210012608383,7213534561883)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335)⟩,⟨powerIntervalFromScaled (1372790001133/2000000000000:ℚ) (5752390262238,5757141106426), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5896771845951,5911343826799)⟩,⟨powerIntervalFromScaled (5365556173201/10000000000000:ℚ) (4005652883966,4011127772140), powerIntervalFromScaled (341419250099081919/500000000000000000:ℚ) (5708644822613,5713424652248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (5111228189/6424368000:ℚ) (6130374423743,6144408086548)⟩,⟨powerIntervalFromScaled (1283122978363/2500000000000:ℚ) (3752598997345,3758094132321), powerIntervalFromScaled (341419250099081919/500000000000000000:ℚ) (5708644822613,5713424652248)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335), powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200)⟩,⟨powerIntervalFromScaled (137056835186347603/250000000000000000:ℚ) (4134347947182,4139803284634), powerIntervalFromScaled (186736023399376059/250000000000000000:ℚ) (6513267894755,6517438294314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5896771845951,5911343826799), powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279)⟩,⟨powerIntervalFromScaled (100249880534372603/250000000000000000:ℚ) (2611117504120,2616357334535), powerIntervalFromScaled (149217583474076059/250000000000000000:ℚ) (4684457828542,4689764328161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5111228189/6424368000:ℚ) (6130374423743,6144408086548), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610)⟩,⟨powerIntervalFromScaled (87015477476097603/250000000000000000:ℚ) (2120663476154,2125579206050), powerIntervalFromScaled (143377519029276059/250000000000000000:ℚ) (4417535459859,4422926971519)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329)⟩,⟨powerIntervalFromScaled (417932008908365279/1000000000000000000:ℚ) (2774731444880,2780047348516), powerIntervalFromScaled (338054273456171451/500000000000000000:ℚ) (5626158089015,5630991210059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9059739299111,9063920645394)⟩,⟨powerIntervalFromScaled (279345145101865279/1000000000000000000:ℚ) (1535018056357,1539318790537), powerIntervalFromScaled (264236336785321451/500000000000000000:ℚ) (3917293999681,3922778748880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610), powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953968139330,9954182747960)⟩,⟨powerIntervalFromScaled (190318934845265279/1000000000000000000:ℚ) (873394868953,876579567851), powerIntervalFromScaled (237676495973871451/500000000000000000:ℚ) (3352591656296,3358066074940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (298730611073472237/1000000000000000000:ℚ) (1694073236399,1698569564999), powerIntervalFromScaled (24738651677054687/40000000000000000:ℚ) (4935627116846,4940832859145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9059739299111,9063920645394), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990)⟩,⟨powerIntervalFromScaled (174526393049972237/1000000000000000000:ℚ) (769001812655,771952548520), powerIntervalFromScaled (19173828684654687/40000000000000000:ℚ) (3394053897616,3399533636704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953968139330,9954182747960), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (42128069824472237/1000000000000000000:ℚ) (95242439490,95906488966), powerIntervalFromScaled (15596913323778687/40000000000000000:ℚ) (2505820008448,2511002837528)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279)⟩,⟨powerIntervalFromScaled (191418646936787779/1000000000000000000:ℚ) (880820963080,884021565851), powerIntervalFromScaled (143760544111873927/250000000000000000:ℚ) (4434888000260,4440274701648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678)⟩,⟨powerIntervalFromScaled (88228846096887779/1000000000000000000:ℚ) (282222803300,283730009057), powerIntervalFromScaled (112783114453023927/250000000000000000:ℚ) (3104599034244,3110025303604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (453519761/377904000:ℚ) (14747804334934,14774728677995)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (79860642346448927/250000000000000000:ℚ) (1869447826906,1874133986055)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091)⟩,⟨powerIntervalFromScaled (14127411101023351/62500000000000000:ℚ) (1124558085386,1128232791187), powerIntervalFromScaled (444216063817694409/1000000000000000000:ℚ) (3034908172218,3040315683836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404)⟩,⟨powerIntervalFromScaled (8492175305317101/62500000000000000:ℚ) (532306668559,534642733680), powerIntervalFromScaled (341612944005294409/1000000000000000000:ℚ) (2063176323966,2068043646587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14747804334934,14774728677995), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16102830751992,16138887724449)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (160578497399794409/1000000000000000000:ℚ) (680409974087,683145595743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091), powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144)⟩,⟨powerIntervalFromScaled (191026625616291077/1000000000000000000:ℚ) (878171432660,881366371933), powerIntervalFromScaled (85260819496369689/200000000000000000:ℚ) (2856793834417,2862142411736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547)⟩,⟨powerIntervalFromScaled (115538653675991077/1000000000000000000:ℚ) (419462530344,421453249401), powerIntervalFromScaled (67338035181349689/200000000000000000:ℚ) (2019635085613,2024464154675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16102830751992,16138887724449), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25689547960449689/200000000000000000:ℚ) (490103933581,492315497710)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066)⟩,⟨powerIntervalFromScaled (79911619154046979/500000000000000000:ℚ) (675712506213,678436258370), powerIntervalFromScaled (6442949216393421/15625000000000000:ℚ) (2720431359302,2725723656610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193)⟩,⟨powerIntervalFromScaled (50337839447696979/500000000000000000:ℚ) (342621044668,344351094206), powerIntervalFromScaled (5271110140487171/15625000000000000:ℚ) (2025463162231,2030297432257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19003249162080,19060615193646)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84543016574953021/500000000000000000:ℚ) (734035393243,736903154443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979)⟩,⟨powerIntervalFromScaled (132516089208911079/1000000000000000000:ℚ) (513083615120,515363617230), powerIntervalFromScaled (80484284544890549/200000000000000000:ℚ) (2624734385220,2629981118253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193), powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466)⟩,⟨powerIntervalFromScaled (91387720860211079/1000000000000000000:ℚ) (297195182326,298759290653), powerIntervalFromScaled (68736109059250549/200000000000000000:ℚ) (2081552260891,2086435314148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19003249162080,19060615193646), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20549284843388,20618888082122)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (211076532205388921/1000000000000000000:ℚ) (1016893820054,1020370007030)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176)⟩,⟨powerIntervalFromScaled (183798074154876949/1000000000000000000:ℚ) (829776486295,832865837100), powerIntervalFromScaled (6562352688825121/20000000000000000:ℚ) (1944524450738,1949284215983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892)⟩,⟨powerIntervalFromScaled (152313101183276949/1000000000000000000:ℚ) (629572622070,632177135667), powerIntervalFromScaled (5745742825031121/20000000000000000:ℚ) (1599574745633,1603957700815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20549284843388,20618888082122), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21346394937111,21422525319514)⟩,⟨powerIntervalFromScaled (257115253198879/20000000000000000:ℚ) (16647551068,16807329281), powerIntervalFromScaled (167165452778923051/1000000000000000000:ℚ) (721816141260,724654324561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419)⟩,⟨powerIntervalFromScaled (175271427813166829/1000000000000000000:ℚ) (773830645559,776792650680), powerIntervalFromScaled (10128961801227949/31250000000000000:ℚ) (1909869101119,1914595438440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896)⟩,⟨powerIntervalFromScaled (153854582265466829/1000000000000000000:ℚ) (638957750078,641586915951), powerIntervalFromScaled (4576178980184287/15625000000000000:ℚ) (1645505720859,1649944793946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21346394937111,21422525319514), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22159616570891,22242551225566)⟩,⟨powerIntervalFromScaled (753016816059551/31250000000000000:ℚ) (41909159434,42253111590), powerIntervalFromScaled (183082077001533171/1000000000000000000:ℚ) (825030804663,828109577807)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068)⟩,⟨powerIntervalFromScaled (167770486073464771/1000000000000000000:ℚ) (725658453555,728505970672), powerIntervalFromScaled (321170633574586341/1000000000000000000:ℚ) (1884327581986,1889028681826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775)⟩,⟨powerIntervalFromScaled (156848106702764771/1000000000000000000:ℚ) (657309672164,659986450234), powerIntervalFromScaled (299916475949586341/1000000000000000000:ℚ) (1703964610317,1708472342647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22159616570891,22242551225566), powerIntervalFromScaled (7597103011/5139494400:ℚ) (22988986553903,23079006126291)⟩,⟨powerIntervalFromScaled (34320018684113659/1000000000000000000:ℚ) (70471114182,70994372476), powerIntervalFromScaled (197991771148835229/1000000000000000000:ℚ) (925623837981,928918431605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (159628238045212769/500000000000000000:ℚ) (1867847691925,1872532233872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (154209473358762769/500000000000000000:ℚ) (1775420241253,1780007835293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (22988986553903,23079006126291), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23834541142203,23931929748652)⟩,⟨powerIntervalFromScaled (21759327695037231/500000000000000000:ℚ) (99897810548,100587151500), powerIntervalFromScaled (211885899274104643/1000000000000000000:ℚ) (1022628859304,1026116035673)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (829171175430312221/1000000000000000000:ℚ) (7593622148075,7596743545586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (862159252696812221/1000000000000000000:ℚ) (8041681715005,8044298753132)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895)⟩,⟨powerIntervalFromScaled (21731148819321313/40000000000000000:ℚ) (4079624618128,4085089010642), powerIntervalFromScaled (743725457273527763/1000000000000000000:ℚ) (6472066906717,6476272280702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593)⟩,⟨powerIntervalFromScaled (28041338772529313/40000000000000000:ℚ) (5933564015473,5938189572145), powerIntervalFromScaled (885476892559227763/1000000000000000000:ℚ) (8363302603782,8365534526845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2766511982842,2783173928262)⟩,⟨powerIntervalFromScaled (23669718405853313/40000000000000000:ℚ) (4625443012374,4630770308860), powerIntervalFromScaled (798107809974827763/1000000000000000000:ℚ) (7179282993428,7182835738123)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395)⟩,⟨powerIntervalFromScaled (308587734464928549/500000000000000000:ℚ) (4920496911330,4925709273031), powerIntervalFromScaled (709042874504839759/1000000000000000000:ℚ) (6033449583071,6038002519795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037)⟩,⟨powerIntervalFromScaled (390510263882828549/500000000000000000:ℚ) (6954553175184,6958325082167), powerIntervalFromScaled (866491017574839759/1000000000000000000:ℚ) (8101124678891,8103671961421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2766511982842,2783173928262), powerIntervalFromScaled (894817157/1511616000:ℚ) (3256166770457,3273284181611)⟩,⟨powerIntervalFromScaled (330382251654128549/500000000000000000:ℚ) (5439532664403,5444479655354), powerIntervalFromScaled (757461875471839759/1000000000000000000:ℚ) (6648484289379,6652537188767)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (614988365219810653/1000000000000000000:ℚ) (4894894977602,4900118381794), powerIntervalFromScaled (700448398024334721/1000000000000000000:ℚ) (5926288474418,5930919223130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233)⟩,⟨powerIntervalFromScaled (783781666538710653/1000000000000000000:ℚ) (6990712456563,6994449822257), powerIntervalFromScaled (864095616455734721/1000000000000000000:ℚ) (8068236322286,8070822279589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3256166770457,3273284181611), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3788527865653,3805749947288)⟩,⟨powerIntervalFromScaled (652443283533210653/1000000000000000000:ℚ) (5339168661056,5344172959269), powerIntervalFromScaled (744026113313034721/1000000000000000000:ℚ) (6475911994199,6480114120705)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267)⟩,⟨powerIntervalFromScaled (156530810195473941/250000000000000000:ℚ) (5025681400252,5030846319400), powerIntervalFromScaled (667749066410370989/1000000000000000000:ℚ) (5524234564345,5529131038943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233), powerIntervalFromScaled (371798021/685265920:ℚ) (2702206856293,2718780286051)⟩,⟨powerIntervalFromScaled (199238613225873941/250000000000000000:ℚ) (7164042443396,7167610386461), powerIntervalFromScaled (836454524894370989/1000000000000000000:ℚ) (7691840774429,7694854907358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3788527865653,3805749947288), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4070857226607,4087989473606)⟩,⟨powerIntervalFromScaled (165008383536998941/250000000000000000:ℚ) (5430692387720,5435644538136), powerIntervalFromScaled (705217924530770989/1000000000000000000:ℚ) (5985682045519,5990270021067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320)⟩,⟨powerIntervalFromScaled (615261883813431291/1000000000000000000:ℚ) (4898094413424,4903316448556), powerIntervalFromScaled (26212340069492621/40000000000000000:ℚ) (5373659236213,5378644155332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2702206856293,2718780286051), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567)⟩,⟨powerIntervalFromScaled (787836267688731291/1000000000000000000:ℚ) (7043919091868,7047605124894), powerIntervalFromScaled (33044267441340621/40000000000000000:ℚ) (7552417097354,7555582932181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4070857226607,4087989473606), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4364020745528,4380962930249)⟩,⟨powerIntervalFromScaled (645306417520531291/1000000000000000000:ℚ) (5253566568535,5258617522575), powerIntervalFromScaled (27569665960084621/40000000000000000:ℚ) (5787481208860,5792208443076)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320), powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521)⟩,⟨powerIntervalFromScaled (143631739216838359/250000000000000000:ℚ) (4429050207342,4434438538346), powerIntervalFromScaled (162011149841202397/250000000000000000:ℚ) (5286357014371,5291390340681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597)⟩,⟨powerIntervalFromScaled (187423112514938359/250000000000000000:ℚ) (6548514990931,6552655161516), powerIntervalFromScaled (205160081149902397/250000000000000000:ℚ) (7479094641117,7482338719780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4364020745528,4380962930249), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4983046549567,4999292176519)⟩,⟨powerIntervalFromScaled (148967183041888359/250000000000000000:ℚ) (4672910860108,4678221516640), powerIntervalFromScaled (169529546695452397/250000000000000000:ℚ) (5650749374772,5655566795948)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (304005469555962769/500000000000000000:ℚ) (4813504063553,4818761240311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (391652130080662769/500000000000000000:ℚ) (6984456162107,6988199524147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4983046549567,4999292176519), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (314692672521762769/500000000000000000:ℚ) (5064205103856,5069351821626)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759)⟩,⟨powerIntervalFromScaled (3633202700241/10000000000000:ℚ) (2258670262774,2263692812835), powerIntervalFromScaled (252908417404831919/500000000000000000:ℚ) (3673017422431,3678513737360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5896771845951,5911343826799)⟩,⟨powerIntervalFromScaled (5365556173201/10000000000000:ℚ) (4005652883966,4011127772140), powerIntervalFromScaled (341419250099081919/500000000000000000:ℚ) (5708644822613,5713424652248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2301965011/2569747200:ℚ) (7901795716317,7910495987592)⟩,⟨powerIntervalFromScaled (420800501551/1250000000000:ℚ) (2019196352435,2024025028956), powerIntervalFromScaled (252908417404831919/500000000000000000:ℚ) (3673017422431,3678513737360)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759), powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192)⟩,⟨powerIntervalFromScaled (59086169886547603/250000000000000000:ℚ) (1200703817081,1204509519812), powerIntervalFromScaled (105785361979726059/250000000000000000:ℚ) (2825704084951,2831040703485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5896771845951,5911343826799), powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279)⟩,⟨powerIntervalFromScaled (100249880534372603/250000000000000000:ℚ) (2611117504120,2616357334535), powerIntervalFromScaled (149217583474076059/250000000000000000:ℚ) (4684457828542,4689764328161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2301965011/2569747200:ℚ) (7901795716317,7910495987592), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9631413519054,9633103894714)⟩,⟨powerIntervalFromScaled (44387337298497603/250000000000000000:ℚ) (788654399108,791650718587), powerIntervalFromScaled (99091986714926059/250000000000000000:ℚ) (2566920329783,2572137022184)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522)⟩,⟨powerIntervalFromScaled (128228537389065279/1000000000000000000:ℚ) (488875369762,491083230211), powerIntervalFromScaled (181599043570721451/500000000000000000:ℚ) (2257554160432,2262575898209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9059739299111,9063920645394)⟩,⟨powerIntervalFromScaled (279345145101865279/1000000000000000000:ℚ) (1535018056357,1539318790537), powerIntervalFromScaled (264236336785321451/500000000000000000:ℚ) (3917293999681,3922778748880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9631413519054,9633103894714), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11536667017651,11544411927932)⟩,⟨powerIntervalFromScaled (31296016848065279/1000000000000000000:ℚ) (61538358260,62007835939), powerIntervalFromScaled (152072863312621451/500000000000000000:ℚ) (1739390443951,1743938317984)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (42128069824472237/1000000000000000000:ℚ) (95242439490,95906488966), powerIntervalFromScaled (13123490159878687/40000000000000000:ℚ) (1944259885212,1949019398780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9059739299111,9063920645394), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990)⟩,⟨powerIntervalFromScaled (174526393049972237/1000000000000000000:ℚ) (769001812655,771952548520), powerIntervalFromScaled (19173828684654687/40000000000000000:ℚ) (3394053897616,3399533636704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11536667017651,11544411927932), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9266117810494687/40000000000000000:ℚ) (1165841800484,1169588453484)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086)⟩,⟨powerIntervalFromScaled (71735207156087779/1000000000000000000:ℚ) (208217630929,209424675232), powerIntervalFromScaled (14758839832902543/62500000000000000:ℚ) (1199186832963,1202989998030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990), powerIntervalFromScaled (371798021/342632960:ℚ) (11900576568543,11910302236433)⟩,⟨powerIntervalFromScaled (192509845421387779/1000000000000000000:ℚ) (888209391565,891425724582), powerIntervalFromScaled (22989457859546293/62500000000000000:ℚ) (2300000445725,2305052498553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14735649852732,14762494862152)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6029033911390043/62500000000000000:ℚ) (321769619986,323424697729)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824)⟩,⟨powerIntervalFromScaled (26903975197592617/500000000000000000:ℚ) (136458223268,137335888923), powerIntervalFromScaled (57985611422548927/250000000000000000:ℚ) (1167983423859,1171733748843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11900576568543,11910302236433), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678)⟩,⟨powerIntervalFromScaled (80786398204892617/500000000000000000:ℚ) (686610023204,689361236804), powerIntervalFromScaled (88006754571648927/250000000000000000:ℚ) (2156258768027,2161203299708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14735649852732,14762494862152), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15894540333113,15929157224938)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68015851558107383/500000000000000000:ℚ) (533210158738,535548832967)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360)⟩,⟨powerIntervalFromScaled (5637614124342101/62500000000000000:ℚ) (291545333264,293088105279), powerIntervalFromScaled (46652440080756881/250000000000000000:ℚ) (848496420915,851627102770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13473160890302,13492031111585)⟩,⟨powerIntervalFromScaled (11933653991685851/62500000000000000:ℚ) (877575930587,880769595301), powerIntervalFromScaled (73430287951056881/250000000000000000:ℚ) (1652492710687,1656940151117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15894540333113,15929157224938), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16491464526681,16530242368442)⟩,⟨powerIntervalFromScaled (496723654793119/250000000000000000:ℚ) (1070809742,1085524700), powerIntervalFromScaled (7055166363670399/62500000000000000:ℚ) (405369714283,407314331446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776)⟩,⟨powerIntervalFromScaled (87910063176990899/1000000000000000000:ℚ) (280725628394,282227079680), powerIntervalFromScaled (187934215454194409/1000000000000000000:ℚ) (857360624108,860510660478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13473160890302,13492031111585), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404)⟩,⟨powerIntervalFromScaled (181267798314190899/1000000000000000000:ℚ) (813044650777,816096525561), powerIntervalFromScaled (288042841862994409/1000000000000000000:ℚ) (1605761613206,1610152241089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16491464526681,16530242368442), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17100076517168,17143201952379)⟩,⟨powerIntervalFromScaled (13787521774905591/1000000000000000000:ℚ) (18450390371,18624612459), powerIntervalFromScaled (128785626783309101/1000000000000000000:ℚ) (491999617311,494216887205)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337)⟩,⟨powerIntervalFromScaled (87328210196991077/1000000000000000000:ℚ) (277999505752,279490448265), powerIntervalFromScaled (95487279916684589/500000000000000000:ℚ) (877819730732,881013917326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886)⟩,⟨powerIntervalFromScaled (172955017442091077/1000000000000000000:ℚ) (758848899893,761775793124), powerIntervalFromScaled (141867319423884589/500000000000000000:ℚ) (1570593155566,1574939690445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17100076517168,17143201952379), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17720402185699,17768064296217)⟩,⟨powerIntervalFromScaled (12116186887165411/500000000000000000:ℚ) (42256780886,42603060605), powerIntervalFromScaled (143346141691008923/1000000000000000000:ℚ) (575868205122,578327524303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160)⟩,⟨powerIntervalFromScaled (11058887933743437/125000000000000000:ℚ) (283362273413,284873850803), powerIntervalFromScaled (39148767484889689/200000000000000000:ℚ) (910221939097,913484595554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547)⟩,⟨powerIntervalFromScaled (20751706666405937/125000000000000000:ℚ) (714519587290,717339961277), powerIntervalFromScaled (56161673816849689/200000000000000000:ℚ) (1546847956754,1551164056572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17720402185699,17768064296217), powerIntervalFromScaled (100510561/75580800:ℚ) (18352467036255,18404857311456)⟩,⟨powerIntervalFromScaled (6661880713690311/200000000000000000:ℚ) (67442905607,67948134367), powerIntervalFromScaled (19568805444956563/125000000000000000:ℚ) (655477412764,658149472044)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306)⟩,⟨powerIntervalFromScaled (45676482892046979/500000000000000000:ℚ) (297029109674,298592593148), powerIntervalFromScaled (25281821128228093/125000000000000000:ℚ) (955056397296,958410960755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956)⟩,⟨powerIntervalFromScaled (80228324809546979/500000000000000000:ℚ) (679651417011,682385125250), powerIntervalFromScaled (34909419998628093/125000000000000000:ℚ) (1534454581672,1538754580572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18352467036255,18404857311456), powerIntervalFromScaled (69462575543/51394944000:ℚ) (18996296207293,19053608514134)⟩,⟨powerIntervalFromScaled (5125883775259407/125000000000000000:ℚ) (91541645408,92185346424), powerIntervalFromScaled (84192682599353021/500000000000000000:ℚ) (729569963272,732426951026)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16670077572354,16710120490239)⟩,⟨powerIntervalFromScaled (1215841687577449/10000000000000000:ℚ) (452107626137,454202451431), powerIntervalFromScaled (181159259299570127/1000000000000000000:ℚ) (812329358903,815379620165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16027079932130,16062611695274)⟩,⟨powerIntervalFromScaled (1863350482542449/10000000000000000:ℚ) (846661539551,849788197779), powerIntervalFromScaled (249786946152470127/1000000000000000000:ℚ) (1302382733037,1306352168170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (18996296207293,19053608514134), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19322630171549,19382476929336)⟩,⟨powerIntervalFromScaled (76673832378429873/1000000000000000000:ℚ) (229618748361,230916124671), powerIntervalFromScaled (1456514751519551/10000000000000000:ℚ) (589528731011,592025667137)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16670077572354,16710120490239), powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634)⟩,⟨powerIntervalFromScaled (124770164881660379/1000000000000000000:ℚ) (469623259265,471772470033), powerIntervalFromScaled (1447715353048273/7812500000000000:ℚ) (839809945549,842921526540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16027079932130,16062611695274), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193)⟩,⟨powerIntervalFromScaled (185079119125760379/1000000000000000000:ℚ) (838289010903,841397233689), powerIntervalFromScaled (1950057259473273/7812500000000000:ℚ) (1301006767378,1304974068214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19322630171549,19382476929336), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19651914482825,19714345036750)⟩,⟨powerIntervalFromScaled (2498365460291283/31250000000000000:ℚ) (244169473037,245526539816), powerIntervalFromScaled (150055577229939621/1000000000000000000:ℚ) (615908302074,618476547784)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17180421532068,17224128642017)⟩,⟨powerIntervalFromScaled (128399411805111079/1000000000000000000:ℚ) (489832984994,492043732707), powerIntervalFromScaled (47474239854111311/250000000000000000:ℚ) (870550706818,873729289626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16626616835005,16666351093528)⟩,⟨powerIntervalFromScaled (184177166654011079/1000000000000000000:ℚ) (832292657779,835387600395), powerIntervalFromScaled (62445257771961311/250000000000000000:ℚ) (1302337412953,1306306777824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19651914482825,19714345036750), powerIntervalFromScaled (5690853331/4111595520:ℚ) (19984152185473,20049216169877)⟩,⟨powerIntervalFromScaled (20717896594888689/250000000000000000:ℚ) (257403755516,258813981031), powerIntervalFromScaled (154109340980888921/1000000000000000000:ℚ) (640513086053,643146317372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17180421532068,17224128642017), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402)⟩,⟨powerIntervalFromScaled (33118368979223909/250000000000000000:ℚ) (512841179422,515120467679), powerIntervalFromScaled (12183053302758567/62500000000000000:ℚ) (904658435838,907909460377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16626616835005,16666351093528), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544)⟩,⟨powerIntervalFromScaled (45907651350673909/250000000000000000:ℚ) (828665712127,831752590774), powerIntervalFromScaled (15644332659402317/62500000000000000:ℚ) (1306387066545,1310362700549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (19984152185473,20049216169877), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20319346302989,20387093639640)⟩,⟨powerIntervalFromScaled (5340263281022683/62500000000000000:ℚ) (269231090805,270687958773), powerIntervalFromScaled (39452831551726091/250000000000000000:ℚ) (663249935294,665941959423)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17698937188959,17746440581454)⟩,⟨powerIntervalFromScaled (136993895781832921/1000000000000000000:ℚ) (538761586100,541116241630), powerIntervalFromScaled (100202315726431191/500000000000000000:ℚ) (942247330284,945575964103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17237847358697,17281971304381)⟩,⟨powerIntervalFromScaled (183440823489132921/1000000000000000000:ℚ) (827407515651,830491591343), powerIntervalFromScaled (125596725392331191/500000000000000000:ℚ) (1313173390058,1317159487687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20319346302989,20387093639640), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20657499838317,20727980734714)⟩,⟨powerIntervalFromScaled (43832151102068809/500000000000000000:ℚ) (279573141793,281070155289), powerIntervalFromScaled (161160119544167079/1000000000000000000:ℚ) (684034555113,686779302118)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17698937188959,17746440581454), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651)⟩,⟨powerIntervalFromScaled (70981091567824447/500000000000000000:ℚ) (567716699362,570153341375), powerIntervalFromScaled (41265131443090549/200000000000000000:ℚ) (983438588329,986849695680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17237847358697,17281971304381), powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466)⟩,⟨powerIntervalFromScaled (91804591777074447/500000000000000000:ℚ) (828523661195,831610223530), powerIntervalFromScaled (50486928048330549/200000000000000000:ℚ) (1322719349406,1326720076959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20657499838317,20727980734714), powerIntervalFromScaled (18202189433/12848736000:ℚ) (20998615774144,21071880721847)⟩,⟨powerIntervalFromScaled (17906121544069451/200000000000000000:ℚ) (288362902359,289893584078), powerIntervalFromScaled (82077166741975553/500000000000000000:ℚ) (702791056732,705582569730)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18225639386578,18277072553436)⟩,⟨powerIntervalFromScaled (147379823828876949/1000000000000000000:ℚ) (599837141862,602362149893), powerIntervalFromScaled (53173317233018903/250000000000000000:ℚ) (1028360001329,1031858111563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17860797298912,17909500554907)⟩,⟨powerIntervalFromScaled (184137023681776949/1000000000000000000:ℚ) (832026099416,835120450186), powerIntervalFromScaled (63508523362718903/250000000000000000:ℚ) (1335053231051,1339072708812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (20998615774144,21071880721847), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21342697073195,21418796846169)⟩,⟨powerIntervalFromScaled (22760475884056097/250000000000000000:ℚ) (295544060214,297101949962), powerIntervalFromScaled (166792605444423051/1000000000000000000:ℚ) (719451592336,722284016427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18225639386578,18277072553436), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376)⟩,⟨powerIntervalFromScaled (153248278719988823/1000000000000000000:ℚ) (635261049006,637880529412), powerIntervalFromScaled (4390175660421121/20000000000000000:ℚ) (1077145548988,1080734824375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17860797298912,17909500554907), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892)⟩,⟨powerIntervalFromScaled (185025658268388823/1000000000000000000:ℚ) (837933209585,841040646171), powerIntervalFromScaled (5119859835753121/20000000000000000:ℚ) (1350208636528,1354250920701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21342697073195,21418796846169), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21689746678516,21768732331506)⟩,⟨powerIntervalFromScaled (1843939712812879/20000000000000000:ℚ) (301070521519,302649171574), powerIntervalFromScaled (169073596893011177/1000000000000000000:ℚ) (733956059822,736823629974)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18760542790512,18816040610307)⟩,⟨powerIntervalFromScaled (159568984524366829/1000000000000000000:ℚ) (674133470575,676853221886), powerIntervalFromScaled (3543335847956641/15625000000000000:ℚ) (1129935001882,1133619204942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18495492076861,18548966667063)⟩,⟨powerIntervalFromScaled (186276378848766829/1000000000000000000:ℚ) (846269834112,849395632618), powerIntervalFromScaled (8072265506316407/31250000000000000:ℚ) (1368224455675,1372293520057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21689746678516,21768732331506), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22039767513753,22121690380676)⟩,⟨powerIntervalFromScaled (2906083462002343/31250000000000000:ℚ) (304906070702,306499039569), powerIntervalFromScaled (170995992512533171/1000000000000000000:ℚ) (746251867671,749148895725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18760542790512,18816040610307), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488)⟩,⟨powerIntervalFromScaled (166343354618396179/1000000000000000000:ℚ) (716605797450,719431274760), powerIntervalFromScaled (1831942785515581/7812500000000000:ℚ) (1186873535322,1190655995774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18495492076861,18548966667063), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896)⟩,⟨powerIntervalFromScaled (187890454877596179/1000000000000000000:ℚ) (857067277070,860216675134), powerIntervalFromScaled (8156054622221699/31250000000000000:ℚ) (1389144819531,1393244536918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22039767513753,22121690380676), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22392762483425,22477674175784)⟩,⟨powerIntervalFromScaled (2919806118065801/31250000000000000:ℚ) (307024147155,308624992146), powerIntervalFromScaled (172558499411203821/1000000000000000000:ℚ) (756293752626,759214613557)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19303661892904,19363360616740)⟩,⟨powerIntervalFromScaled (173572779806264771/1000000000000000000:ℚ) (762835219147,765771497756), powerIntervalFromScaled (1213277917409973/5000000000000000:ℚ) (1248111357691,1251994939111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896), powerIntervalFromScaled (371798021/274106368:ℚ) (19141956750757,19200397070060)⟩,⟨powerIntervalFromScaled (189869134474264771/1000000000000000000:ℚ) (870363267745,873541446996), powerIntervalFromScaled (1320189345280973/5000000000000000:ℚ) (1413019034134,1417153157456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22392762483425,22477674175784), powerIntervalFromScaled (151194485779/102789888000:ℚ) (22748734473192,22836686878508)⟩,⟨powerIntervalFromScaled (467566084154527/5000000000000000:ℚ) (307407726798,309009995795), powerIntervalFromScaled (173759846370535229/1000000000000000000:ℚ) (764043644584,766982762141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19303661892904,19363360616740), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591)⟩,⟨powerIntervalFromScaled (4531465726184261/25000000000000000:ℚ) (812984215861,816035954355), powerIntervalFromScaled (251275449114586341/1000000000000000000:ℚ) (1313803355576,1317790421866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19141956750757,19200397070060), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775)⟩,⟨powerIntervalFromScaled (4805341128224261/25000000000000000:ℚ) (886201890874,889413958976), powerIntervalFromScaled (267445963329286341/1000000000000000000:ℚ) (1439901496641,1444073639810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (22748734473192,22836686878508), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23107686350114,23198731630383)⟩,⟨powerIntervalFromScaled (93231808914213659/1000000000000000000:ℚ) (306049301478,307646524208), powerIntervalFromScaled (4364969578295739/25000000000000000:ℚ) (769470574584,772422406403)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (148774659326812769/500000000000000000:ℚ) (1684238312613,1688723216978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (154209473358762769/500000000000000000:ℚ) (1775420241253,1780007835293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23107686350114,23198731630383), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23834541142203,23931929748652)⟩,⟨powerIntervalFromScaled (27694317505587231/500000000000000000:ℚ) (142389285804,143295996295), powerIntervalFromScaled (211885899274104643/1000000000000000000:ℚ) (1022628859304,1026116035673)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T12Pack4Fast.wy smallRowParametersB3T12Pack4Fast.wz smallRowParametersB3T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8103060273129/8000000000000:ℚ),(7802564273129/8000000000000:ℚ),(-61061/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357), powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120)⟩,⟨powerIntervalFromScaled (32212975322421313/40000000000000000:ℚ) (7274877873693,7278334191613), powerIntervalFromScaled (965321310764227763/1000000000000000000:ℚ) (9494576542521,9495311738672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (232871063/642436800:ℚ) (1139908906677,1151535406577)⟩,⟨powerIntervalFromScaled (30196272492593313/40000000000000000:ℚ) (6615554874553,6619636769968), powerIntervalFromScaled (918745131139227763/1000000000000000000:ℚ) (8829085684626,8830727350016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593)⟩,⟨powerIntervalFromScaled (28041338772529313/40000000000000000:ℚ) (5933564015473,5938189572145), powerIntervalFromScaled (885476892559227763/1000000000000000000:ℚ) (8363302603782,8365534526845)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120), powerIntervalFromScaled (1401204777/4282912000:ℚ) (915359430776,925644096718)⟩,⟨powerIntervalFromScaled (447764255898778549/500000000000000000:ℚ) (8503182326354,8505240957121), powerIntervalFromScaled (970203755696739759/1000000000000000000:ℚ) (9565227924394,9565862714066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1139908906677,1151535406577), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1397817564182,1410729393528)⟩,⟨powerIntervalFromScaled (423509991058278549/500000000000000000:ℚ) (7835034483660,7837888890010), powerIntervalFromScaled (920122183088339759/1000000000000000000:ℚ) (8848538769176,8850154972054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037)⟩,⟨powerIntervalFromScaled (390510263882828549/500000000000000000:ℚ) (6954553175184,6958325082167), powerIntervalFromScaled (866491017574839759/1000000000000000000:ℚ) (8101124678891,8103671961421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (915359430776,925644096718), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433)⟩,⟨powerIntervalFromScaled (907305330818710653/1000000000000000000:ℚ) (8668010074623,8669860106373), powerIntervalFromScaled (978106847281134721/1000000000000000000:ℚ) (9679943550082,9680413656615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1397817564182,1410729393528), powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438)⟩,⟨powerIntervalFromScaled (863219973518210653/1000000000000000000:ℚ) (8056224600861,8058824633444), powerIntervalFromScaled (929861033940534721/1000000000000000000:ℚ) (8986505444662,8987939238651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2055471739030,2070723937037), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233)⟩,⟨powerIntervalFromScaled (783781666538710653/1000000000000000000:ℚ) (6990712456563,6994449822257), powerIntervalFromScaled (864095616455734721/1000000000000000000:ℚ) (8068236322286,8070822279589)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575)⟩,⟨powerIntervalFromScaled (226137566787773941/250000000000000000:ℚ) (8629359809631,8631259178280), powerIntervalFromScaled (38873296741340621/40000000000000000:ℚ) (9588832671098,9589433741126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1998521942815,2013615920599)⟩,⟨powerIntervalFromScaled (216867722362173941/250000000000000000:ℚ) (8114590428224,8117121818331), powerIntervalFromScaled (37117468242680621/40000000000000000:ℚ) (8959190175039,8960660335449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567)⟩,⟨powerIntervalFromScaled (193316509662973941/250000000000000000:ℚ) (6853323104365,6857190215664), powerIntervalFromScaled (33948447418444621/40000000000000000:ℚ) (7858033605422,7860861991584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348)⟩,⟨powerIntervalFromScaled (221859069046163359/250000000000000000:ℚ) (8390511456434,8392709942845), powerIntervalFromScaled (237906304027202397/250000000000000000:ℚ) (9297283088271,9298294499752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1998521942815,2013615920599), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2341985184520,2357925134488)⟩,⟨powerIntervalFromScaled (215001359092663359/250000000000000000:ℚ) (8012177917592,8014829335055), powerIntervalFromScaled (228667016763277397/250000000000000000:ℚ) (8771570839247,8773287412591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597)⟩,⟨powerIntervalFromScaled (187423112514938359/250000000000000000:ℚ) (6548514990931,6552655161516), powerIntervalFromScaled (205160081149902397/250000000000000000:ℚ) (7479094641117,7482338719780)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (460428507702462769/500000000000000000:ℚ) (8858925058991,8860527640938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2341985184520,2357925134488), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (446745740774112769/500000000000000000:ℚ) (8474774877388,8476868980683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (391652130080662769/500000000000000000:ℚ) (6984456162107,6988199524147)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335)⟩,⟨powerIntervalFromScaled (1372790001133/2000000000000:ℚ) (5752390262238,5757141106426), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (698613189/1070728000:ℚ) (4010082504046,4027242039634)⟩,⟨powerIntervalFromScaled (3624828980183/5000000000000:ℚ) (6233599362894,6237999400367), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5896771845951,5911343826799)⟩,⟨powerIntervalFromScaled (5365556173201/10000000000000:ℚ) (4005652883966,4011127772140), powerIntervalFromScaled (341419250099081919/500000000000000000:ℚ) (5708644822613,5713424652248)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335), powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200)⟩,⟨powerIntervalFromScaled (137056835186347603/250000000000000000:ℚ) (4134347947182,4139803284634), powerIntervalFromScaled (186736023399376059/250000000000000000:ℚ) (6513267894755,6517438294314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4010082504046,4027242039634), powerIntervalFromScaled (232871063/321218400:ℚ) (5024285823610,5040471768780)⟩,⟨powerIntervalFromScaled (159203140446847603/250000000000000000:ℚ) (5152266261018,5157369735319), powerIntervalFromScaled (196384817021701059/250000000000000000:ℚ) (7013760812956,7017476015952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5896771845951,5911343826799), powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279)⟩,⟨powerIntervalFromScaled (100249880534372603/250000000000000000:ℚ) (2611117504120,2616357334535), powerIntervalFromScaled (149217583474076059/250000000000000000:ℚ) (4684457828542,4689764328161)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329)⟩,⟨powerIntervalFromScaled (417932008908365279/1000000000000000000:ℚ) (2774731444880,2780047348516), powerIntervalFromScaled (338054273456171451/500000000000000000:ℚ) (5626158089015,5630991210059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5024285823610,5040471768780), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6161049300141,6175009158078)⟩,⟨powerIntervalFromScaled (568236293833465279/1000000000000000000:ℚ) (4357971178046,4363378424983), powerIntervalFromScaled (382429248084821451/500000000000000000:ℚ) (6744105142986,6748072468752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9059739299111,9063920645394)⟩,⟨powerIntervalFromScaled (279345145101865279/1000000000000000000:ℚ) (1535018056357,1539318790537), powerIntervalFromScaled (264236336785321451/500000000000000000:ℚ) (3917293999681,3922778748880)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329), powerIntervalFromScaled (159992501/171316480:ℚ) (8638593488420,8644503068086)⟩,⟨powerIntervalFromScaled (401474255640372237/1000000000000000000:ℚ) (2615661289686,2620903435184), powerIntervalFromScaled (277344926241259877/500000000000000000:ℚ) (4206162096321,4211603912460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6161049300141,6175009158078), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6775911360491,6788246222238)⟩,⟨powerIntervalFromScaled (587099940225172237/1000000000000000000:ℚ) (4572209668053,4577554760397), powerIntervalFromScaled (352719138784759877/500000000000000000:ℚ) (5988430610008,5993016584784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9059739299111,9063920645394), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963885606065,9964054061244)⟩,⟨powerIntervalFromScaled (269519156324572237/1000000000000000000:ℚ) (1456333468470,1460528480957), powerIntervalFromScaled (207784638836259877/500000000000000000:ℚ) (2751710821959,2757016913269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8638593488420,8644503068086), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (352753319001610259/1000000000000000000:ℚ) (2162799348543,2167749076592), powerIntervalFromScaled (20858411927418687/40000000000000000:ℚ) (3841150039296,3846640901941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6775911360491,6788246222238), powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630)⟩,⟨powerIntervalFromScaled (576710408914110259/1000000000000000000:ℚ) (4453807069344,4459188410746), powerIntervalFromScaled (28309140439134687/40000000000000000:ℚ) (6017021596463,6021586647452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963885606065,9964054061244), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990)⟩,⟨powerIntervalFromScaled (228549100978110259/1000000000000000000:ℚ) (1142959742427,1146666792853), powerIntervalFromScaled (15557243456838687/40000000000000000:ℚ) (2496459979303,2501637425583)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10760780962855,10764485887674)⟩,⟨powerIntervalFromScaled (307091480297287779/1000000000000000000:ℚ) (1764202406246,1768777751714), powerIntervalFromScaled (30733815274258793/62500000000000000:ℚ) (3523804389883,3529295933691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630), powerIntervalFromScaled (232871063/256974720:ℚ) (8099566315933,8107547734823)⟩,⟨powerIntervalFromScaled (572785295582387779/1000000000000000000:ℚ) (4409334185094,4414727934838), powerIntervalFromScaled (44786337471108793/62500000000000000:ℚ) (6127948064601,6132430026218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990), powerIntervalFromScaled (371798021/342632960:ℚ) (11900576568543,11910302236433)⟩,⟨powerIntervalFromScaled (192509845421387779/1000000000000000000:ℚ) (888209391565,891425724582), powerIntervalFromScaled (22989457859546293/62500000000000000:ℚ) (2300000445725,2305052498553)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10760780962855,10764485887674), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279)⟩,⟨powerIntervalFromScaled (132381298624842617/500000000000000000:ℚ) (1418722006683,1422864259128), powerIntervalFromScaled (116501644713848927/250000000000000000:ℚ) (3256173693544,3261632762896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8099566315933,8107547734823), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8808726211925,8813948874675)⟩,⟨powerIntervalFromScaled (287744565955042617/500000000000000000:ℚ) (4439954303282,4445339581117), powerIntervalFromScaled (183032010886898927/250000000000000000:ℚ) (6324306130824,6328633699474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11900576568543,11910302236433), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678)⟩,⟨powerIntervalFromScaled (80786398204892617/500000000000000000:ℚ) (686610023204,689361236804), powerIntervalFromScaled (88006754571648927/250000000000000000:ℚ) (2156258768027,2161203299708)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091)⟩,⟨powerIntervalFromScaled (14127411101023351/62500000000000000:ℚ) (1124558085386,1128232791187), powerIntervalFromScaled (444216063817694409/1000000000000000000:ℚ) (3034908172218,3040315683836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8808726211925,8813948874675), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9549675234288,9551731667916)⟩,⟨powerIntervalFromScaled (36560525514617101/62500000000000000:ℚ) (4547837163254,4553190095248), powerIntervalFromScaled (754486309700694409/1000000000000000000:ℚ) (6610140484123,6614227123812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404)⟩,⟨powerIntervalFromScaled (8492175305317101/62500000000000000:ℚ) (532306668559,534642733680), powerIntervalFromScaled (341612944005294409/1000000000000000000:ℚ) (2063176323966,2068043646587)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13754123928539,13774722326280)⟩,⟨powerIntervalFromScaled (255988055302691077/1000000000000000000:ℚ) (1350170375786,1354212602704), powerIntervalFromScaled (186674280211434589/500000000000000000:ℚ) (2350873502633,2355960348802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9549675234288,9551731667916), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932123516487,9932439622453)⟩,⟨powerIntervalFromScaled (640216325685391077/1000000000000000000:ℚ) (5192784903903,5197867724260), powerIntervalFromScaled (365403877256834589/500000000000000000:ℚ) (6307553784330,6311894883965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886)⟩,⟨powerIntervalFromScaled (172955017442091077/1000000000000000000:ℚ) (758848899893,761775793124), powerIntervalFromScaled (141867319423884589/500000000000000000:ℚ) (1570593155566,1574939690445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13754123928539,13774722326280), powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144)⟩,⟨powerIntervalFromScaled (30187703158943437/125000000000000000:ℚ) (1239399066769,1243268541126), powerIntervalFromScaled (72663684429509689/200000000000000000:ℚ) (2258653381688,2263675919470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932123516487,9932439622453), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10321050490850,10322581824526)⟩,⟨powerIntervalFromScaled (81459638141668437/125000000000000000:ℚ) (5329957682872,5334967100265), powerIntervalFromScaled (149103692670549689/200000000000000000:ℚ) (6495008440582,6499194388223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547)⟩,⟨powerIntervalFromScaled (20751706666405937/125000000000000000:ℚ) (714519587290,717339961277), powerIntervalFromScaled (56161673816849689/200000000000000000:ℚ) (1546847956754,1551164056572)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15060936539291,15089920939969)⟩,⟨powerIntervalFromScaled (113991696108896979/500000000000000000:ℚ) (1138804881135,1142504667538), powerIntervalFromScaled (44284132605878093/125000000000000000:ℚ) (2176505588564,2181466110213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10321050490850,10322581824526), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10717582807516,10721070390866)⟩,⟨powerIntervalFromScaled (332434223564046979/500000000000000000:ℚ) (5489250596294,5494168171988), powerIntervalFromScaled (95266823042303093/125000000000000000:ℚ) (6708840656068,6712839777861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956)⟩,⟨powerIntervalFromScaled (80228324809546979/500000000000000000:ℚ) (679651417011,682385125250), powerIntervalFromScaled (34909419998628093/125000000000000000:ℚ) (1534454581672,1538754580572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15060936539291,15089920939969), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066)⟩,⟨powerIntervalFromScaled (2154439698750449/10000000000000000:ℚ) (1047962570901,1051497719338), powerIntervalFromScaled (10819427140514967/31250000000000000:ℚ) (2104207829820,2109109943850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10717582807516,10721070390866), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11122054821081,11127609139587)⟩,⟨powerIntervalFromScaled (6798353038229449/10000000000000000:ℚ) (5671788285078,5676592147574), powerIntervalFromScaled (12196203776155921/15625000000000000:ℚ) (6948489335454,6952267007527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193)⟩,⟨powerIntervalFromScaled (1562964104623449/10000000000000000:ℚ) (653915010146,656583039568), powerIntervalFromScaled (4361663753549671/15625000000000000:ℚ) (1533414125420,1537712765815)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16430837097804,16469187603351)⟩,⟨powerIntervalFromScaled (203893515671711079/1000000000000000000:ℚ) (966450611516,969828024407), powerIntervalFromScaled (21198315791502317/62500000000000000:ℚ) (2041558718866,2046407222592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11122054821081,11127609139587), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11534484503714,11542217696359)⟩,⟨powerIntervalFromScaled (696590506370911079/1000000000000000000:ℚ) (5878385884846,5883050484791), powerIntervalFromScaled (50047845246427317/62500000000000000:ℚ) (7214441598709,7217959098219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544)⟩,⟨powerIntervalFromScaled (153544843652411079/1000000000000000000:ℚ) (637068382626,639692602311), powerIntervalFromScaled (17527010952239817/62500000000000000:ℚ) (1543803727367,1548115886057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16430837097804,16469187603351), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979)⟩,⟨powerIntervalFromScaled (193341767129332921/1000000000000000000:ℚ) (893855505096,897083796881), powerIntervalFromScaled (66627133266190549/200000000000000000:ℚ) (1988380967448,1993181714830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11534484503714,11542217696359), powerIntervalFromScaled (232871063/214145600:ℚ) (11954889559969,11964915397953)⟩,⟨powerIntervalFromScaled (715146414131932921/1000000000000000000:ℚ) (6109923802690,6114419470630), powerIntervalFromScaled (164554185147990549/200000000000000000:ℚ) (7507646050054,7510859787816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544), powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466)⟩,⟨powerIntervalFromScaled (152213398780632921/1000000000000000000:ℚ) (628967124806,631570040762), powerIntervalFromScaled (56628499760250549/200000000000000000:ℚ) (1565778916858,1570119324793)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176)⟩,⟨powerIntervalFromScaled (183798074154876949/1000000000000000000:ℚ) (829776486295,832865837100), powerIntervalFromScaled (6562352688825121/20000000000000000:ℚ) (1944524450738,1949284215983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11954889559969,11964915397953), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12383287435209,12395721301283)⟩,⟨powerIntervalFromScaled (735514949044176949/1000000000000000000:ℚ) (6367345374638,6371637877119), powerIntervalFromScaled (16931675313639121/20000000000000000:ℚ) (7829105755971,7831966853511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892)⟩,⟨powerIntervalFromScaled (152313101183276949/1000000000000000000:ℚ) (629572622070,632177135667), powerIntervalFromScaled (5745742825031121/20000000000000000:ℚ) (1599574745633,1603957700815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419)⟩,⟨powerIntervalFromScaled (175271427813166829/1000000000000000000:ℚ) (773830645559,776792650680), powerIntervalFromScaled (10128961801227949/31250000000000000:ℚ) (1909869101119,1914595438440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12383287435209,12395721301283), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12819695323625,12834654192020)⟩,⟨powerIntervalFromScaled (757707626353066829/1000000000000000000:ℚ) (6651654256505,6655704351720), powerIntervalFromScaled (27256694127384199/31250000000000000:ℚ) (8179875764410,8182329632667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896)⟩,⟨powerIntervalFromScaled (153854582265466829/1000000000000000000:ℚ) (638957750078,641586915951), powerIntervalFromScaled (4576178980184287/15625000000000000:ℚ) (1645505720859,1649944793946)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068)⟩,⟨powerIntervalFromScaled (167770486073464771/1000000000000000000:ℚ) (725658453555,728505970672), powerIntervalFromScaled (321170633574586341/1000000000000000000:ℚ) (1884327581986,1889028681826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12819695323625,12834654192020), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13264130175885,13281732592808)⟩,⟨powerIntervalFromScaled (781735582199464771/1000000000000000000:ℚ) (6963911625365,6967674619491), powerIntervalFromScaled (899672106042486341/1000000000000000000:ℚ) (8561060536936,8563046457522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775)⟩,⟨powerIntervalFromScaled (156848106702764771/1000000000000000000:ℚ) (657309672164,659986450234), powerIntervalFromScaled (299916475949586341/1000000000000000000:ℚ) (1703964610317,1708472342647)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19745501365980,19808671052035)⟩,⟨powerIntervalFromScaled (200439970387595357/1000000000000000000:ℚ) (942491500859,945820631382), powerIntervalFromScaled (282056645940709183/1000000000000000000:ℚ) (1556962955355,1561292086060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13264130175885,13281732592808), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13489362945754,13508332077812)⟩,⟨powerIntervalFromScaled (830473867809895357/1000000000000000000:ℚ) (7611159801625,7614262184501), powerIntervalFromScaled (891767152262009183/1000000000000000000:ℚ) (8450751955151,8452875945209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19800216026774,19863818812160)⟩,⟨powerIntervalFromScaled (194925194375095357/1000000000000000000:ℚ) (904633485828,907884458088), powerIntervalFromScaled (271219116567809183/1000000000000000000:ℚ) (1469851595390,1474065213878)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19745501365980,19808671052035), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (99002485215064247/500000000000000000:ℚ) (925714517500,929009298013), powerIntervalFromScaled (140414931701112769/500000000000000000:ℚ) (1547021950560,1551338275364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13489362945754,13508332077812), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (422155485988664247/500000000000000000:ℚ) (7798238852396,7801134678187), powerIntervalFromScaled (453221852712412769/500000000000000000:ℚ) (8655916565750,8657782062489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19800216026774,19863818812160), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (99002485215064247/500000000000000000:ℚ) (925714517500,929009298013), powerIntervalFromScaled (137679198661412769/500000000000000000:ℚ) (1502933595642,1507191966782)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (829171175430312221/1000000000000000000:ℚ) (7593622148075,7596743545586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895)⟩,⟨powerIntervalFromScaled (21731148819321313/40000000000000000:ℚ) (4079624618128,4085089010642), powerIntervalFromScaled (743725457273527763/1000000000000000000:ℚ) (6472066906717,6476272280702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (232871063/642436800:ℚ) (1139908906677,1151535406577)⟩,⟨powerIntervalFromScaled (30196272492593313/40000000000000000:ℚ) (6615554874553,6619636769968), powerIntervalFromScaled (918745131139227763/1000000000000000000:ℚ) (8829085684626,8830727350016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593)⟩,⟨powerIntervalFromScaled (28041338772529313/40000000000000000:ℚ) (5933564015473,5938189572145), powerIntervalFromScaled (885476892559227763/1000000000000000000:ℚ) (8363302603782,8365534526845)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (285031504213578549/500000000000000000:ℚ) (4378573598106,4383975539061), powerIntervalFromScaled (744572591107534721/1000000000000000000:ℚ) (6482902761982,6487098975514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1139908906677,1151535406577), powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438)⟩,⟨powerIntervalFromScaled (409147308362778549/500000000000000000:ℚ) (7447700891833,7450978144230), powerIntervalFromScaled (955651899691034721/1000000000000000000:ℚ) (9355150384589,9356081421569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1676220561812,1690268836593), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233)⟩,⟨powerIntervalFromScaled (369428154873028549/500000000000000000:ℚ) (6409897133287,6414154540140), powerIntervalFromScaled (902020734177534721/1000000000000000000:ℚ) (8593922101617,8595866479551)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320)⟩,⟨powerIntervalFromScaled (150172913694148941/250000000000000000:ℚ) (4728595462350,4733885681806), powerIntervalFromScaled (27200229079084621/40000000000000000:ℚ) (5673877750484,5678680260045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1998521942815,2013615920599)⟩,⟨powerIntervalFromScaled (216867722362173941/250000000000000000:ℚ) (8114590428224,8117121818331), powerIntervalFromScaled (37117468242680621/40000000000000000:ℚ) (8959190175039,8960660335449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2476161862017,2492366117233), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567)⟩,⟨powerIntervalFromScaled (193316509662973941/250000000000000000:ℚ) (6853323104365,6857190215664), powerIntervalFromScaled (33948447418444621/40000000000000000:ℚ) (7858033605422,7860861991584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320), powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521)⟩,⟨powerIntervalFromScaled (143631739216838359/250000000000000000:ℚ) (4429050207342,4434438538346), powerIntervalFromScaled (162011149841202397/250000000000000000:ℚ) (5286357014371,5291390340681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1998521942815,2013615920599), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2341985184520,2357925134488)⟩,⟨powerIntervalFromScaled (215001359092663359/250000000000000000:ℚ) (8012177917592,8014829335055), powerIntervalFromScaled (228667016763277397/250000000000000000:ℚ) (8771570839247,8773287412591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2938799367350,2955664428567), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597)⟩,⟨powerIntervalFromScaled (187423112514938359/250000000000000000:ℚ) (6548514990931,6552655161516), powerIntervalFromScaled (205160081149902397/250000000000000000:ℚ) (7479094641117,7482338719780)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (304005469555962769/500000000000000000:ℚ) (4813504063553,4818761240311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2341985184520,2357925134488), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (446745740774112769/500000000000000000:ℚ) (8474774877388,8476868980683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3443857398389,3461054997597), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (391652130080662769/500000000000000000:ℚ) (6984456162107,6988199524147)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759)⟩,⟨powerIntervalFromScaled (3633202700241/10000000000000:ℚ) (2258670262774,2263692812835), powerIntervalFromScaled (252908417404831919/500000000000000000:ℚ) (3673017422431,3678513737360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (698613189/1070728000:ℚ) (4010082504046,4027242039634)⟩,⟨powerIntervalFromScaled (3624828980183/5000000000000:ℚ) (6233599362894,6237999400367), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5896771845951,5911343826799)⟩,⟨powerIntervalFromScaled (5365556173201/10000000000000:ℚ) (4005652883966,4011127772140), powerIntervalFromScaled (341419250099081919/500000000000000000:ℚ) (5708644822613,5713424652248)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759), powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192)⟩,⟨powerIntervalFromScaled (59086169886547603/250000000000000000:ℚ) (1200703817081,1204509519812), powerIntervalFromScaled (105785361979726059/250000000000000000:ℚ) (2825704084951,2831040703485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4010082504046,4027242039634), powerIntervalFromScaled (232871063/321218400:ℚ) (5024285823610,5040471768780)⟩,⟨powerIntervalFromScaled (159203140446847603/250000000000000000:ℚ) (5152266261018,5157369735319), powerIntervalFromScaled (196384817021701059/250000000000000000:ℚ) (7013760812956,7017476015952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5896771845951,5911343826799), powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279)⟩,⟨powerIntervalFromScaled (100249880534372603/250000000000000000:ℚ) (2611117504120,2616357334535), powerIntervalFromScaled (149217583474076059/250000000000000000:ℚ) (4684457828542,4689764328161)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522)⟩,⟨powerIntervalFromScaled (128228537389065279/1000000000000000000:ℚ) (488875369762,491083230211), powerIntervalFromScaled (181599043570721451/500000000000000000:ℚ) (2257554160432,2262575898209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5024285823610,5040471768780), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6161049300141,6175009158078)⟩,⟨powerIntervalFromScaled (568236293833465279/1000000000000000000:ℚ) (4357971178046,4363378424983), powerIntervalFromScaled (382429248084821451/500000000000000000:ℚ) (6744105142986,6748072468752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7388144049600,7398602165279), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9059739299111,9063920645394)⟩,⟨powerIntervalFromScaled (279345145101865279/1000000000000000000:ℚ) (1535018056357,1539318790537), powerIntervalFromScaled (264236336785321451/500000000000000000:ℚ) (3917293999681,3922778748880)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030)⟩,⟨powerIntervalFromScaled (126888393645972237/1000000000000000000:ℚ) (481385731810,483570913246), powerIntervalFromScaled (132155407276559877/500000000000000000:ℚ) (1415166013225,1419303200923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6161049300141,6175009158078), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6775911360491,6788246222238)⟩,⟨powerIntervalFromScaled (587099940225172237/1000000000000000000:ℚ) (4572209668053,4577554760397), powerIntervalFromScaled (352719138784759877/500000000000000000:ℚ) (5988430610008,5993016584784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9059739299111,9063920645394), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963885606065,9964054061244)⟩,⟨powerIntervalFromScaled (269519156324572237/1000000000000000000:ℚ) (1456333468470,1460528480957), powerIntervalFromScaled (207784638836259877/500000000000000000:ℚ) (2751710821959,2757016913269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (96150777752610259/1000000000000000000:ℚ) (320232830401,321882304027), powerIntervalFromScaled (9879047056694687/40000000000000000:ℚ) (1280904037543,1284839907169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6775911360491,6788246222238), powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630)⟩,⟨powerIntervalFromScaled (576710408914110259/1000000000000000000:ℚ) (4453807069344,4459188410746), powerIntervalFromScaled (28309140439134687/40000000000000000:ℚ) (6017021596463,6021586647452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963885606065,9964054061244), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990)⟩,⟨powerIntervalFromScaled (228549100978110259/1000000000000000000:ℚ) (1142959742427,1146666792853), powerIntervalFromScaled (15557243456838687/40000000000000000:ℚ) (2496459979303,2501637425583)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086)⟩,⟨powerIntervalFromScaled (71735207156087779/1000000000000000000:ℚ) (208217630929,209424675232), powerIntervalFromScaled (14758839832902543/62500000000000000:ℚ) (1199186832963,1202989998030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630), powerIntervalFromScaled (232871063/256974720:ℚ) (8099566315933,8107547734823)⟩,⟨powerIntervalFromScaled (572785295582387779/1000000000000000000:ℚ) (4409334185094,4414727934838), powerIntervalFromScaled (44786337471108793/62500000000000000:ℚ) (6127948064601,6132430026218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990), powerIntervalFromScaled (371798021/342632960:ℚ) (11900576568543,11910302236433)⟩,⟨powerIntervalFromScaled (192509845421387779/1000000000000000000:ℚ) (888209391565,891425724582), powerIntervalFromScaled (22989457859546293/62500000000000000:ℚ) (2300000445725,2305052498553)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824)⟩,⟨powerIntervalFromScaled (26903975197592617/500000000000000000:ℚ) (136458223268,137335888923), powerIntervalFromScaled (57985611422548927/250000000000000000:ℚ) (1167983423859,1171733748843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8099566315933,8107547734823), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8808726211925,8813948874675)⟩,⟨powerIntervalFromScaled (287744565955042617/500000000000000000:ℚ) (4439954303282,4445339581117), powerIntervalFromScaled (183032010886898927/250000000000000000:ℚ) (6324306130824,6328633699474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11900576568543,11910302236433), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678)⟩,⟨powerIntervalFromScaled (80786398204892617/500000000000000000:ℚ) (686610023204,689361236804), powerIntervalFromScaled (88006754571648927/250000000000000000:ℚ) (2156258768027,2161203299708)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360)⟩,⟨powerIntervalFromScaled (5637614124342101/62500000000000000:ℚ) (291545333264,293088105279), powerIntervalFromScaled (46652440080756881/250000000000000000:ℚ) (848496420915,851627102770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8808726211925,8813948874675), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9175216426553,9178907797275)⟩,⟨powerIntervalFromScaled (38890674706123351/62500000000000000:ℚ) (4980072090141,4985257988460), powerIntervalFromScaled (176648629374906881/250000000000000000:ℚ) (6002859526256,6007434966888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12937459868879,12953112229678), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13473160890302,13492031111585)⟩,⟨powerIntervalFromScaled (11933653991685851/62500000000000000:ℚ) (877575930587,880769595301), powerIntervalFromScaled (73430287951056881/250000000000000000:ℚ) (1652492710687,1656940151117)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776)⟩,⟨powerIntervalFromScaled (87910063176990899/1000000000000000000:ℚ) (280725628394,282227079680), powerIntervalFromScaled (187934215454194409/1000000000000000000:ℚ) (857360624108,860510660478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9175216426553,9178907797275), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9549675234288,9551731667916)⟩,⟨powerIntervalFromScaled (630361401662990899/1000000000000000000:ℚ) (5075750063890,5080891241673), powerIntervalFromScaled (717837288237894409/1000000000000000000:ℚ) (6143736678831,6148206569205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13473160890302,13492031111585), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404)⟩,⟨powerIntervalFromScaled (181267798314190899/1000000000000000000:ℚ) (813044650777,816096525561), powerIntervalFromScaled (288042841862994409/1000000000000000000:ℚ) (1605761613206,1610152241089)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337)⟩,⟨powerIntervalFromScaled (87328210196991077/1000000000000000000:ℚ) (277999505752,279490448265), powerIntervalFromScaled (95487279916684589/500000000000000000:ℚ) (877819730732,881013917326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9549675234288,9551731667916), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932123516487,9932439622453)⟩,⟨powerIntervalFromScaled (640216325685391077/1000000000000000000:ℚ) (5192784903903,5197867724260), powerIntervalFromScaled (365403877256834589/500000000000000000:ℚ) (6307553784330,6311894883965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14020406390947,14042667701404), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886)⟩,⟨powerIntervalFromScaled (172955017442091077/1000000000000000000:ℚ) (758848899893,761775793124), powerIntervalFromScaled (141867319423884589/500000000000000000:ℚ) (1570593155566,1574939690445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160)⟩,⟨powerIntervalFromScaled (11058887933743437/125000000000000000:ℚ) (283362273413,284873850803), powerIntervalFromScaled (39148767484889689/200000000000000000:ℚ) (910221939097,913484595554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932123516487,9932439622453), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10321050490850,10322581824526)⟩,⟨powerIntervalFromScaled (81459638141668437/125000000000000000:ℚ) (5329957682872,5334967100265), powerIntervalFromScaled (149103692670549689/200000000000000000:ℚ) (6495008440582,6499194388223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14579224459172,14605052704886), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547)⟩,⟨powerIntervalFromScaled (20751706666405937/125000000000000000:ℚ) (714519587290,717339961277), powerIntervalFromScaled (56161673816849689/200000000000000000:ℚ) (1546847956754,1551164056572)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306)⟩,⟨powerIntervalFromScaled (45676482892046979/500000000000000000:ℚ) (297029109674,298592593148), powerIntervalFromScaled (25281821128228093/125000000000000000:ℚ) (955056397296,958410960755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10321050490850,10322581824526), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10717582807516,10721070390866)⟩,⟨powerIntervalFromScaled (332434223564046979/500000000000000000:ℚ) (5489250596294,5494168171988), powerIntervalFromScaled (95266823042303093/125000000000000000:ℚ) (6708840656068,6712839777861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15149642734344,15179216342547), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956)⟩,⟨powerIntervalFromScaled (80228324809546979/500000000000000000:ℚ) (679651417011,682385125250), powerIntervalFromScaled (34909419998628093/125000000000000000:ℚ) (1534454581672,1538754580572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306), powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634)⟩,⟨powerIntervalFromScaled (959874562182449/10000000000000000:ℚ) (319433828185,321080383775), powerIntervalFromScaled (6578712292946217/31250000000000000:ℚ) (1012947778231,1016416375782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10717582807516,10721070390866), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11122054821081,11127609139587)⟩,⟨powerIntervalFromScaled (6798353038229449/10000000000000000:ℚ) (5671788285078,5676592147574), powerIntervalFromScaled (12196203776155921/15625000000000000:ℚ) (6948489335454,6952267007527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15731688421984,15765188365956), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193)⟩,⟨powerIntervalFromScaled (1562964104623449/10000000000000000:ℚ) (653915010146,656583039568), powerIntervalFromScaled (4361663753549671/15625000000000000:ℚ) (1533414125420,1537712765815)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402)⟩,⟨powerIntervalFromScaled (102387714166611079/1000000000000000000:ℚ) (351216956557,352977352579), powerIntervalFromScaled (13784256472777317/62500000000000000:ℚ) (1084648269325,1088251267938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11122054821081,11127609139587), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11534484503714,11542217696359)⟩,⟨powerIntervalFromScaled (696590506370911079/1000000000000000000:ℚ) (5878385884846,5883050484791), powerIntervalFromScaled (50047845246427317/62500000000000000:ℚ) (7214441598709,7217959098219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16325388308151,16362998073193), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544)⟩,⟨powerIntervalFromScaled (153544843652411079/1000000000000000000:ℚ) (637068382626,639692602311), powerIntervalFromScaled (17527010952239817/62500000000000000:ℚ) (1543803727367,1548115886057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651)⟩,⟨powerIntervalFromScaled (110566398362132921/1000000000000000000:ℚ) (393205834172,395110070342), powerIntervalFromScaled (46470735893890549/200000000000000000:ℚ) (1171027746096,1174783280710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11534484503714,11542217696359), powerIntervalFromScaled (232871063/214145600:ℚ) (11954889559969,11964915397953)⟩,⟨powerIntervalFromScaled (715146414131932921/1000000000000000000:ℚ) (6109923802690,6114419470630), powerIntervalFromScaled (164554185147990549/200000000000000000:ℚ) (7507646050054,7510859787816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16930768773101,16972674323544), powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466)⟩,⟨powerIntervalFromScaled (152213398780632921/1000000000000000000:ℚ) (628967124806,631570040762), powerIntervalFromScaled (56628499760250549/200000000000000000:ℚ) (1565778916858,1570119324793)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376)⟩,⟨powerIntervalFromScaled (120535721634876949/1000000000000000000:ℚ) (446390276939,448467131919), powerIntervalFromScaled (4918926334655121/20000000000000000:ℚ) (1273062906818,1276986389117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11954889559969,11964915397953), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12383287435209,12395721301283)⟩,⟨powerIntervalFromScaled (735514949044176949/1000000000000000000:ℚ) (6367345374638,6371637877119), powerIntervalFromScaled (16931675313639121/20000000000000000:ℚ) (7829105755971,7831966853511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17547855804273,17594245551466), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892)⟩,⟨powerIntervalFromScaled (152313101183276949/1000000000000000000:ℚ) (629572622070,632177135667), powerIntervalFromScaled (5745742825031121/20000000000000000:ℚ) (1599574745633,1603957700815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488)⟩,⟨powerIntervalFromScaled (132307482006266829/1000000000000000000:ℚ) (511897155371,514173662308), powerIntervalFromScaled (8166764149965449/31250000000000000:ℚ) (1391826063082,1395929674886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12383287435209,12395721301283), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12819695323625,12834654192020)⟩,⟨powerIntervalFromScaled (757707626353066829/1000000000000000000:ℚ) (6651654256505,6655704351720), powerIntervalFromScaled (27256694127384199/31250000000000000:ℚ) (8179875764410,8182329632667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18176675008654,18227739779892), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896)⟩,⟨powerIntervalFromScaled (153854582265466829/1000000000000000000:ℚ) (638957750078,641586915951), powerIntervalFromScaled (4576178980184287/15625000000000000:ℚ) (1645505720859,1649944793946)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591)⟩,⟨powerIntervalFromScaled (145893090621164771/1000000000000000000:ℚ) (590966365860,593467233044), powerIntervalFromScaled (278534190375386341/1000000000000000000:ℚ) (1528474143719,1532766319652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12819695323625,12834654192020), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13264130175885,13281732592808)⟩,⟨powerIntervalFromScaled (781735582199464771/1000000000000000000:ℚ) (6963911625365,6967674619491), powerIntervalFromScaled (899672106042486341/1000000000000000000:ℚ) (8561060536936,8563046457522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18817251624554,18873184632896), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775)⟩,⟨powerIntervalFromScaled (156848106702764771/1000000000000000000:ℚ) (657309672164,659986450234), powerIntervalFromScaled (299916475949586341/1000000000000000000:ℚ) (1703964610317,1708472342647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (148774659326812769/500000000000000000:ℚ) (1684238312613,1688723216978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13264130175885,13281732592808), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (807609598480995357/1000000000000000000:ℚ) (7305233261510,7308658566796), powerIntervalFromScaled (464483491205862769/500000000000000000:ℚ) (8973811341354,8975262051167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19469610532827,19530607347775), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (154209473358762769/500000000000000000:ℚ) (1775420241253,1780007835293)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T13Pack4Fast.wy smallRowParametersB3T13Pack4Fast.wz smallRowParametersB3T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7569550273129/8000000000000:ℚ),(5523358273129/8000000000000:ℚ),(-22751/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936)⟩,⟨powerIntervalFromScaled (30575058875157313/40000000000000000:ℚ) (6737860427804,6741833404164), powerIntervalFromScaled (945291516515727763/1000000000000000000:ℚ) (9206494251798,9207630680598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357), powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120)⟩,⟨powerIntervalFromScaled (32212975322421313/40000000000000000:ℚ) (7274877873693,7278334191613), powerIntervalFromScaled (965321310764227763/1000000000000000000:ℚ) (9494576542521,9495311738672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586)⟩,⟨powerIntervalFromScaled (25444106904557313/40000000000000000:ℚ) (5143828479408,5148936195084), powerIntervalFromScaled (845314254497627763/1000000000000000000:ℚ) (7811859670078,7814740193550)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284)⟩,⟨powerIntervalFromScaled (420785938770478549/500000000000000000:ℚ) (7761090907774,7764028286946), powerIntervalFromScaled (929538371862039759/1000000000000000000:ℚ) (8981923497520,8983363400375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120), powerIntervalFromScaled (1401204777/4282912000:ℚ) (915359430776,925644096718)⟩,⟨powerIntervalFromScaled (447764255898778549/500000000000000000:ℚ) (8503182326354,8505240957121), powerIntervalFromScaled (970203755696739759/1000000000000000000:ℚ) (9565227924394,9565862714066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631)⟩,⟨powerIntervalFromScaled (350737373303128549/500000000000000000:ℚ) (5939053320374,5943674950908), powerIntervalFromScaled (801745507103739759/1000000000000000000:ℚ) (7227419528531,7230923953512)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626)⟩,⟨powerIntervalFromScaled (863413003499410653/1000000000000000000:ℚ) (8058872018041,8061468950686), powerIntervalFromScaled (453898352167074833/500000000000000000:ℚ) (8674909257022,8676750454933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (915359430776,925644096718), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1073417905029,1084670809902)⟩,⟨powerIntervalFromScaled (924551197271810653/1000000000000000000:ℚ) (8911198408602,8912732162311), powerIntervalFromScaled (480733293661124833/500000000000000000:ℚ) (9438915146978,9439728894840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365)⟩,⟨powerIntervalFromScaled (717936196125510653/1000000000000000000:ℚ) (6144980667104,6149449603808), powerIntervalFromScaled (384030465950074833/500000000000000000:ℚ) (6785640191102,6789569714382)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1803715821291,1818209676058)⟩,⟨powerIntervalFromScaled (217557027308789921/250000000000000000:ℚ) (8152519441710,8155005888654), powerIntervalFromScaled (893403256443762533/1000000000000000000:ℚ) (8473545218643,8475640854216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1073417905029,1084670809902), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1157491178370,1169213376658)⟩,⟨powerIntervalFromScaled (233781934793789921/250000000000000000:ℚ) (9061400475657,9062733923589), powerIntervalFromScaled (954259803568862533/1000000000000000000:ℚ) (9335131658660,9336090561094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3281380135164,3298511196922)⟩,⟨powerIntervalFromScaled (180549489287189921/250000000000000000:ℚ) (6198658208441,6203085637867), powerIntervalFromScaled (748223317045662533/1000000000000000000:ℚ) (6529666106763,6533822478021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1803715821291,1818209676058), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681)⟩,⟨powerIntervalFromScaled (866231365368973573/1000000000000000000:ℚ) (8097557643242,8100109130037), powerIntervalFromScaled (889271208229634721/1000000000000000000:ℚ) (8416017708185,8418184730769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1157491178370,1169213376658), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433)⟩,⟨powerIntervalFromScaled (935006699693773573/1000000000000000000:ℚ) (9059677008638,9061012776114), powerIntervalFromScaled (953893672521734721/1000000000000000000:ℚ) (9329868869284,9330835086740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3281380135164,3298511196922), powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523)⟩,⟨powerIntervalFromScaled (715740089584773573/1000000000000000000:ℚ) (6117378658799,6121868667394), powerIntervalFromScaled (741504776842334721/1000000000000000000:ℚ) (6443689253295,6447918488928)⟩⟩])))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2060824092604,2076090777421)⟩,⟨powerIntervalFromScaled (215305850941623941/250000000000000000:ℚ) (8028857843049,8031489844076), powerIntervalFromScaled (88413190221767739/100000000000000000:ℚ) (8344641833909,8346896612703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1335809135702,1348434066244)⟩,⟨powerIntervalFromScaled (233497268721048941/250000000000000000:ℚ) (9045191310804,9046546554663), powerIntervalFromScaled (95263588344367739/100000000000000000:ℚ) (9311796560131,9312787863514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3587457294738,3604683807857)⟩,⟨powerIntervalFromScaled (177091025180723941/250000000000000000:ℚ) (6024963928245,6029523130773), powerIntervalFromScaled (73387069550177739/100000000000000000:ℚ) (6346439306116,6350748896174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2060824092604,2076090777421), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2196239685510,2211851662909)⟩,⟨powerIntervalFromScaled (1670325770208643/1953125000000000:ℚ) (7946569026600,7949296313318), powerIntervalFromScaled (877988301835670989/1000000000000000000:ℚ) (8259573392467,8261931572678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1335809135702,1348434066244), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1430085704440,1443141685493)⟩,⟨powerIntervalFromScaled (3640928875345411/3906250000000000:ℚ) (9018004585525,9019396289200), powerIntervalFromScaled (950489797525870989/1000000000000000000:ℚ) (9280986782461,9282020731859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3587457294738,3604683807857), powerIntervalFromScaled (649651937/1027898880:ℚ) (3745958295065,3763185567637)⟩,⟨powerIntervalFromScaled (2734661733882911/3906250000000000:ℚ) (5921626807050,5926260875461), powerIntervalFromScaled (725324981622270989/1000000000000000000:ℚ) (6238138314014,6242534771722)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2196239685510,2211851662909), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217)⟩,⟨powerIntervalFromScaled (833692478623731291/1000000000000000000:ℚ) (7654546113003,7657601197006), powerIntervalFromScaled (35068136124472621/40000000000000000:ℚ) (8241817060352,8244196659173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1430085704440,1443141685493), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575)⟩,⟨powerIntervalFromScaled (919120496187931291/1000000000000000000:ℚ) (8834386966463,8836021699234), powerIntervalFromScaled (38132752048752621/40000000000000000:ℚ) (9321607548510,9322585239876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3745958295065,3763185567637), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294)⟩,⟨powerIntervalFromScaled (674295958616031291/1000000000000000000:ℚ) (5604007469168,5608854594616), powerIntervalFromScaled (28869261686252621/40000000000000000:ℚ) (6192776373704,6197208385318)⟩⟩])

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2784085787810,2800770699660)⟩,⟨powerIntervalFromScaled (203930219963363359/250000000000000000:ℚ) (7413303899833,7416617272878), powerIntervalFromScaled (171674069676483381/200000000000000000:ℚ) (7989803006690,7992480388556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1841661274958,1856279444134)⟩,⟨powerIntervalFromScaled (227542501351513359/250000000000000000:ℚ) (8708256522670,8710054906915), powerIntervalFromScaled (188712848301763381/200000000000000000:ℚ) (9181784500912,9182954724804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294), powerIntervalFromScaled (5846867433/8565824000:ℚ) (4416617355017,4433515525817)⟩,⟨powerIntervalFromScaled (163111599309438359/250000000000000000:ℚ) (5339206104302,5344210381657), powerIntervalFromScaled (139813121979063381/200000000000000000:ℚ) (5909104419869,5913747378692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2784085787810,2800770699660), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131)⟩,⟨powerIntervalFromScaled (158752573838784323/200000000000000000:ℚ) (7121922588093,7125532282635), powerIntervalFromScaled (209027920638402397/250000000000000000:ℚ) (7687208381973,7690227616154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1841661274958,1856279444134), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348)⟩,⟨powerIntervalFromScaled (179539965434444323/200000000000000000:ℚ) (8533495870973,8535516493002), powerIntervalFromScaled (232588533459702397/250000000000000000:ℚ) (8993509127865,8994933577485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/8565824000:ℚ) (4416617355017,4433515525817), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248)⟩,⟨powerIntervalFromScaled (125400275316444323/200000000000000000:ℚ) (5036042466903,5041202533917), powerIntervalFromScaled (168214631458227397/250000000000000000:ℚ) (5586461273592,5591319399670)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (408546530665162769/500000000000000000:ℚ) (7431636240496,7434930392108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (460428507702462769/500000000000000000:ℚ) (8858925058991,8860527640938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (325141102138362769/500000000000000000:ℚ) (5313201271281,5318219940442)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298)⟩,⟨powerIntervalFromScaled (1400049388351/5000000000000:ℚ) (1540388701731,1544696428571), powerIntervalFromScaled (182062388954851059/250000000000000000:ℚ) (6275134786312,6279501882338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200)⟩,⟨powerIntervalFromScaled (3344110013/6250000000:ℚ) (3989229801606,3994706744705), powerIntervalFromScaled (218720831242376059/250000000000000000:ℚ) (8216685857828,8219095673681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329)⟩,⟨powerIntervalFromScaled (1035019581671/10000000000000:ℚ) (356847866472,358627970157), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (21531877034794687/40000000000000000:ℚ) (4024770316697,4030242686246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (218543258265765279/1000000000000000000:ℚ) (1070190476930,1073766960993), powerIntervalFromScaled (31765644616366687/40000000000000000:ℚ) (7126910219693,7130514989574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14449839324654687/40000000000000000:ℚ) (2239746227689,2244754893303)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16684381069847,16724525688810)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288912499816312221/1000000000000000000:ℚ) (1612890877531,1617290302656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279)⟩,⟨powerIntervalFromScaled (191418646936787779/1000000000000000000:ℚ) (880820963080,884021565851), powerIntervalFromScaled (143760544111873927/250000000000000000:ℚ) (4434888000260,4440274701648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (412096637676212221/1000000000000000000:ℚ) (2717987538835,2723278735892)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16684381069847,16724525688810), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18338817203554,18391104270316)⟩,⟨powerIntervalFromScaled (33079176091505591/1000000000000000000:ℚ) (66759017217,67260146254), powerIntervalFromScaled (18685553250382899/62500000000000000:ℚ) (1696058941967,1700557566789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091)⟩,⟨powerIntervalFromScaled (14127411101023351/62500000000000000:ℚ) (1124558085386,1128232791187), powerIntervalFromScaled (444216063817694409/1000000000000000000:ℚ) (3034908172218,3040315683836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458)⟩,⟨powerIntervalFromScaled (155372836224505591/1000000000000000000:ℚ) (648244718731,650898075908), powerIntervalFromScaled (25408483020020399/62500000000000000:ℚ) (2664262374361,2669528548990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18338817203554,18391104270316), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556)⟩,⟨powerIntervalFromScaled (19030181070790311/200000000000000000:ℚ) (315351266709,316982865473), powerIntervalFromScaled (380765610924908923/1000000000000000000:ℚ) (2419821923372,2424953306495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091), powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144)⟩,⟨powerIntervalFromScaled (191026625616291077/1000000000000000000:ℚ) (878171432660,881366371933), powerIntervalFromScaled (85260819496369689/200000000000000000:ℚ) (2856793834417,2862142411736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693)⟩,⟨powerIntervalFromScaled (40379286147030311/200000000000000000:ℚ) (952572317444,955921872528), powerIntervalFromScaled (470772081938608923/1000000000000000000:ℚ) (3305222497137,3310689899751)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21897766654702,21978494719320)⟩,⟨powerIntervalFromScaled (1213519897032977/7812500000000000:ℚ) (647985460565,650638145125), powerIntervalFromScaled (230436992858653021/500000000000000000:ℚ) (3203609429479,3209058343130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066)⟩,⟨powerIntervalFromScaled (79911619154046979/500000000000000000:ℚ) (675712506213,678436258370), powerIntervalFromScaled (6442949216393421/15625000000000000:ℚ) (2720431359302,2725723656610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467)⟩,⟨powerIntervalFromScaled (7644205732222533/31250000000000000:ℚ) (1262946212262,1266853605567), powerIntervalFromScaled (265679839616003021/500000000000000000:ℚ) (3948781054287,3954262627231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21897766654702,21978494719320), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111)⟩,⟨powerIntervalFromScaled (42711457871769451/200000000000000000:ℚ) (1034504604179,1038014384016), powerIntervalFromScaled (539217581404288921/1000000000000000000:ℚ) (4034889731017,4040360712477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979)⟩,⟨powerIntervalFromScaled (132516089208911079/1000000000000000000:ℚ) (513083615120,515363617230), powerIntervalFromScaled (80484284544890549/200000000000000000:ℚ) (2624734385220,2629981118253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467), powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172)⟩,⟨powerIntervalFromScaled (56690148152169451/200000000000000000:ℚ) (1568284407704,1572628007062), powerIntervalFromScaled (588205666510388921/1000000000000000000:ℚ) (4584869220928,4590210164626)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24787571847218,24893436235645)⟩,⟨powerIntervalFromScaled (6764917163300879/20000000000000000:ℚ) (2033362808512,2038204088180), powerIntervalFromScaled (514256544392023051/1000000000000000000:ℚ) (3763427048496,3768921826992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176)⟩,⟨powerIntervalFromScaled (183798074154876949/1000000000000000000:ℚ) (829776486295,832865837100), powerIntervalFromScaled (6562352688825121/20000000000000000:ℚ) (1944524450738,1949284215983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290)⟩,⟨powerIntervalFromScaled (7736091934858879/20000000000000000:ℚ) (2476428101238,2481593851107), powerIntervalFromScaled (551749564356523051/1000000000000000000:ℚ) (4173439393732,4178887599840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24787571847218,24893436235645), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369)⟩,⟨powerIntervalFromScaled (5753347330071963/15625000000000000:ℚ) (2303519607442,2308574120812), powerIntervalFromScaled (549641074381833171/1000000000000000000:ℚ) (4150024167342,4155476710995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419)⟩,⟨powerIntervalFromScaled (175271427813166829/1000000000000000000:ℚ) (773830645559,776792650680), powerIntervalFromScaled (10128961801227949/31250000000000000:ℚ) (1909869101119,1914595438440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049)⟩,⟨powerIntervalFromScaled (12667876417928301/31250000000000000:ℚ) (2653063210142,2658323966033), powerIntervalFromScaled (575138964949833171/1000000000000000000:ℚ) (4435984954775,4441371348668)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26819958630363,26944469913450)⟩,⟨powerIntervalFromScaled (397672924418013659/1000000000000000000:ℚ) (2579348779494,2584572092455), powerIntervalFromScaled (584538149864735229/1000000000000000000:ℚ) (4542922525030,4548277014280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068)⟩,⟨powerIntervalFromScaled (167770486073464771/1000000000000000000:ℚ) (725658453555,728505970672), powerIntervalFromScaled (321170633574586341/1000000000000000000:ℚ) (1884327581986,1889028681826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396)⟩,⟨powerIntervalFromScaled (422938441104513659/1000000000000000000:ℚ) (2823712184890,2829048019878), powerIntervalFromScaled (597538977759335229/1000000000000000000:ℚ) (4692171357341,4697475056416)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26819958630363,26944469913450), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (213307931518037231/500000000000000000:ℚ) (2859864459527,2865214190464), powerIntervalFromScaled (618940717916504643/1000000000000000000:ℚ) (4941191764877,4946395055246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (159628238045212769/500000000000000000:ℚ) (1867847691925,1872532233872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (219747998953987231/500000000000000000:ℚ) (2987639060505,2993032492392), powerIntervalFromScaled (618940717916504643/1000000000000000000:ℚ) (4941191764877,4946395055246)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (120138137/321218400:ℚ) (1218889185753,1230935846551)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (327027211726,332295980716)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (41508637136590311/200000000000000000:ℚ) (991978205755,995406084563), powerIntervalFromScaled (729111781533112221/1000000000000000000:ℚ) (6286055454079,6290413820800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1218889185753,1230935846551), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (53860456942970311/200000000000000000:ℚ) (1454611772049,1458804401407), powerIntervalFromScaled (749951012360012221/1000000000000000000:ℚ) (6551834124906,6555971434298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (327027211726,332295980716), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (74239485107690311/200000000000000000:ℚ) (2330996139713,2336069589016), powerIntervalFromScaled (839137209762712221/1000000000000000000:ℚ) (7728119247681,7731093286597)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364)⟩,⟨powerIntervalFromScaled (20369805497445313/40000000000000000:ℚ) (3709658074394,3715154162477), powerIntervalFromScaled (628025857218589741/1000000000000000000:ℚ) (5048138859473,5053293221447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (713423611/1284873600:ℚ) (2839241505728,2855995142396)⟩,⟨powerIntervalFromScaled (23378433549317313/40000000000000000:ℚ) (4542039616422,4547394384591), powerIntervalFromScaled (689702749345389741/1000000000000000000:ℚ) (5793171656736,5797895032330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762)⟩,⟨powerIntervalFromScaled (27325302855853313/40000000000000000:ℚ) (5712257890714,5717035345249), powerIntervalFromScaled (791291546569489741/1000000000000000000:ℚ) (7089362696326,7093004411497)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794)⟩,⟨powerIntervalFromScaled (272785783718490123/500000000000000000:ℚ) (4104950643231,4110410980373), powerIntervalFromScaled (604535642661135819/1000000000000000000:ℚ) (4773128105111,4778401275591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2839241505728,2855995142396), powerIntervalFromScaled (2455702391/4282912000:ℚ) (3041265149853,3058228417607)⟩,⟨powerIntervalFromScaled (314006975327840123/500000000000000000:ℚ) (5047998221377,5053152649929), powerIntervalFromScaled (679704020149135819/1000000000000000000:ℚ) (5670178855180,5674983759003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263)⟩,⟨powerIntervalFromScaled (362046628045040123/500000000000000000:ℚ) (6222577660512,6226986370020), powerIntervalFromScaled (778166366546435819/1000000000000000000:ℚ) (6917238723703,6921045981445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531)⟩,⟨powerIntervalFromScaled (272679195815262803/500000000000000000:ℚ) (4102593863360,4108054587750), powerIntervalFromScaled (602910917779427763/1000000000000000000:ℚ) (4754289378699,4759569837446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (3041265149853,3058228417607), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895)⟩,⟨powerIntervalFromScaled (317681007597062803/500000000000000000:ℚ) (5135029696028,5140141812543), powerIntervalFromScaled (685328922565727763/1000000000000000000:ℚ) (5739266162131,5744025754552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263), powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586)⟩,⟨powerIntervalFromScaled (364092983662512803/500000000000000000:ℚ) (6274329635557,6278697374049), powerIntervalFromScaled (781244267160327763/1000000000000000000:ℚ) (6957480987131,6961250107725)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4297486231157,4314479848409)⟩,⟨powerIntervalFromScaled (278322468314228549/500000000000000000:ℚ) (4227965531728,4233402879044), powerIntervalFromScaled (23456516941130557/40000000000000000:ℚ) (4564349591254,4569697233100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895), powerIntervalFromScaled (1028855169/1713164800:ℚ) (3358210513338,3375377615066)⟩,⟨powerIntervalFromScaled (325277579981378549/500000000000000000:ℚ) (5316478857051,5321495722745), powerIntervalFromScaled (27056759494566557/40000000000000000:ℚ) (5629954606021,5634785313697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2449765882676,2465920891793)⟩,⟨powerIntervalFromScaled (370750416145028549/500000000000000000:ℚ) (6443638882066,6447868159889), powerIntervalFromScaled (30764864798522557/40000000000000000:ℚ) (6799415086166,6803331988585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4297486231157,4314479848409), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150)⟩,⟨powerIntervalFromScaled (276905540830685329/500000000000000000:ℚ) (4196373632024,4201817399586), powerIntervalFromScaled (1166384641525299/2000000000000000:ℚ) (4527560720345,4532920025945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1028855169/1713164800:ℚ) (3358210513338,3375377615066), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3467584406772,3484788682882)⟩,⟨powerIntervalFromScaled (325856080994085329/500000000000000000:ℚ) (5330379024594,5335388208336), powerIntervalFromScaled (1354239785089099/2000000000000000:ℚ) (5638529301639,5643354544505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2449765882676,2465920891793), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573)⟩,⟨powerIntervalFromScaled (370305728609535329/500000000000000000:ℚ) (6432284933677,6436523706285), powerIntervalFromScaled (1535928711221499/2000000000000000:ℚ) (6784386421944,6788317091884)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579)⟩,⟨powerIntervalFromScaled (137531833525842389/250000000000000000:ℚ) (4155420449437,4160872010905), powerIntervalFromScaled (11582430398966439/20000000000000000:ℚ) (4481196389463,4486569758778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3467584406772,3484788682882), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3578827588219,3596053133410)⟩,⟨powerIntervalFromScaled (163025931955067389/250000000000000000:ℚ) (5335085903548,5340092473760), powerIntervalFromScaled (13541117606306439/20000000000000000:ℚ) (5637746019332,5642571762205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2712624148188,2729212398922)⟩,⟨powerIntervalFromScaled (184696950317267389/250000000000000000:ℚ) (6409023778576,6413281909995), powerIntervalFromScaled (15317463677074439/20000000000000000:ℚ) (6757256651006,6761212048298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879)⟩,⟨powerIntervalFromScaled (545596485453667501/1000000000000000000:ℚ) (4105226154314,4110686446054), powerIntervalFromScaled (574203668317639759/1000000000000000000:ℚ) (4425388379905,4430777727247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3578827588219,3596053133410), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395)⟩,⟨powerIntervalFromScaled (651732845102067501/1000000000000000000:ℚ) (5330627616027,5335636661893), powerIntervalFromScaled (676230314934139759/1000000000000000000:ℚ) (5627647147823,5632479322758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2712624148188,2729212398922), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631)⟩,⟨powerIntervalFromScaled (736032122778467501/1000000000000000000:ℚ) (6373925584828,6378212687772), powerIntervalFromScaled (762850658937239759/1000000000000000000:ℚ) (6718105424507,6722096219493)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4911622869318,4927968085812)⟩,⟨powerIntervalFromScaled (540221469680810653/1000000000000000000:ℚ) (4045933248906,4051402672290), powerIntervalFromScaled (568442078542900639/1000000000000000000:ℚ) (4360290548586,4365697205436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3806937229417,3824156372509)⟩,⟨powerIntervalFromScaled (650602641011110653/1000000000000000000:ℚ) (5317049063913,5322065615546), powerIntervalFromScaled (674646722834000639/1000000000000000000:ℚ) (5608291782159,5613136209087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2989798420571,3006714414075)⟩,⟨powerIntervalFromScaled (732346836854510653/1000000000000000000:ℚ) (6327083637246,6331408956083), powerIntervalFromScaled (758899516668700639/1000000000000000000:ℚ) (6667035424818,6671071881777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4911622869318,4927968085812), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844)⟩,⟨powerIntervalFromScaled (534005375309215839/1000000000000000000:ℚ) (3977706896242,3983185220910), powerIntervalFromScaled (280920121734024833/500000000000000000:ℚ) (4286079162128,4291503781029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3806937229417,3824156372509), powerIntervalFromScaled (331943657/513949440:ℚ) (3923811276604,3941002144570)⟩,⟨powerIntervalFromScaled (648716394436615839/1000000000000000000:ℚ) (5294411889146,5299440838751), powerIntervalFromScaled (336154403729074833/500000000000000000:ℚ) (5579755718870,5584618027309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2989798420571,3006714414075), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365)⟩,⟨powerIntervalFromScaled (727734526757115839/1000000000000000000:ℚ) (6268614492182,6272986786614), powerIntervalFromScaled (377011344171374833/500000000000000000:ℚ) (6604172538765,6608264400107)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5235119755559,5250976175175)⟩,⟨powerIntervalFromScaled (131737864830864921/250000000000000000:ℚ) (3900735345146,3906221613302), powerIntervalFromScaled (554401853161762533/1000000000000000000:ℚ) (4202953322969,4208395782557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3923811276604,3941002144570), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4042569789207,4059715268696)⟩,⟨powerIntervalFromScaled (161519387492839921/250000000000000000:ℚ) (5262794487065,5267840511089), powerIntervalFromScaled (669220466411362533/1000000000000000000:ℚ) (5542131505272,5547017057127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3281380135164,3298511196922)⟩,⟨powerIntervalFromScaled (180549489287189921/250000000000000000:ℚ) (6198658208441,6203085637867), powerIntervalFromScaled (748223317045662533/1000000000000000000:ℚ) (6529666106763,6533822478021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5235119755559,5250976175175), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687)⟩,⟨powerIntervalFromScaled (519063163268373573/1000000000000000000:ℚ) (3815230459729,3820722891555), powerIntervalFromScaled (546130814802834721/1000000000000000000:ℚ) (4111135495964,4116594807256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4042569789207,4059715268696), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (642689734094873573/1000000000000000000:ℚ) (5222292074730,5227359557034), powerIntervalFromScaled (665385811438034721/1000000000000000000:ℚ) (5495528546203,5500442359690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3281380135164,3298511196922), powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523)⟩,⟨powerIntervalFromScaled (715740089584773573/1000000000000000000:ℚ) (6117378658799,6121868667394), powerIntervalFromScaled (741504776842334721/1000000000000000000:ℚ) (6443689253295,6447918488928)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5741030244244,5755937247290)⟩,⟨powerIntervalFromScaled (123309689194898941/250000000000000000:ℚ) (3539586995919,3545079483681), powerIntervalFromScaled (543971150578770989/1000000000000000000:ℚ) (4087267692154,4092730885468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267)⟩,⟨powerIntervalFromScaled (156530810195473941/250000000000000000:ℚ) (5025681400252,5030846319400), powerIntervalFromScaled (667749066410370989/1000000000000000000:ℚ) (5524234564345,5529131038943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523), powerIntervalFromScaled (649651937/1027898880:ℚ) (3745958295065,3763185567637)⟩,⟨powerIntervalFromScaled (173128481186223941/250000000000000000:ℚ) (5827903045458,5832602689651), powerIntervalFromScaled (740810570024870989/1000000000000000000:ℚ) (6434826293622,6439062943602)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5741030244244,5755937247290), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6092145502241,6106270143272)⟩,⟨powerIntervalFromScaled (472775696218231291/1000000000000000000:ℚ) (3325914484217,3331385075438), powerIntervalFromScaled (20888973889536621/40000000000000000:ℚ) (3849423273299,3854913580024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320)⟩,⟨powerIntervalFromScaled (615261883813431291/1000000000000000000:ℚ) (4898094413424,4903316448556), powerIntervalFromScaled (26212340069492621/40000000000000000:ℚ) (5373659236213,5378644155332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3745958295065,3763185567637), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294)⟩,⟨powerIntervalFromScaled (674295958616031291/1000000000000000000:ℚ) (5604007469168,5608854594616), powerIntervalFromScaled (28869261686252621/40000000000000000:ℚ) (6192776373704,6197208385318)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6092145502241,6106270143272), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311)⟩,⟨powerIntervalFromScaled (102950115797088359/250000000000000000:ℚ) (2715117501902,2720407402629), powerIntervalFromScaled (126326427777627397/250000000000000000:ℚ) (3667564649487,3673060951660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320), powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521)⟩,⟨powerIntervalFromScaled (143631739216838359/250000000000000000:ℚ) (4429050207342,4434438538346), powerIntervalFromScaled (162011149841202397/250000000000000000:ℚ) (5286357014371,5291390340681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248)⟩,⟨powerIntervalFromScaled (154184456398663359/250000000000000000:ℚ) (4915370504667,4920585093412), powerIntervalFromScaled (176781646123827397/250000000000000000:ℚ) (6009503007616,6014073580627)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (222455532463162769/500000000000000000:ℚ) (3041888261145,3047297758295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (304005469555962769/500000000000000000:ℚ) (4813504063553,4818761240311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (325141102138362769/500000000000000000:ℚ) (5313201271281,5318219940442)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192)⟩,⟨powerIntervalFromScaled (278968676101/1250000000000:ℚ) (1103685050515,1107322522193), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329)⟩,⟨powerIntervalFromScaled (1035019581671/10000000000000:ℚ) (356847866472,358627970157), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117), powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249457519365334721/1000000000000000000:ℚ) (1299859496103,1303825015713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522)⟩,⟨powerIntervalFromScaled (128228537389065279/1000000000000000000:ℚ) (488875369762,491083230211), powerIntervalFromScaled (181599043570721451/500000000000000000:ℚ) (2257554160432,2262575898209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12545778536774,12559144204525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (121606707309771451/500000000000000000:ℚ) (1252329922609,1256220302071)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520)⟩,⟨powerIntervalFromScaled (55615248682390123/500000000000000000:ℚ) (396681240610,398597071012), powerIntervalFromScaled (284227545903027763/1000000000000000000:ℚ) (1574604206010,1578955828789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030)⟩,⟨powerIntervalFromScaled (126888393645972237/1000000000000000000:ℚ) (481385731810,483570913246), powerIntervalFromScaled (132155407276559877/500000000000000000:ℚ) (1415166013225,1419303200923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12545778536774,12559144204525), powerIntervalFromScaled (14941994551/12848736000:ℚ) (13791693514477,13812525066393)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (115327944190327763/1000000000000000000:ℚ) (418338886521,420325956135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (6466416500633313/40000000000000000:ℚ) (687157222908,689909808575), powerIntervalFromScaled (349892024345389741/1000000000000000000:ℚ) (2137069126513,2141998240981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (96150777752610259/1000000000000000000:ℚ) (320232830401,321882304027), powerIntervalFromScaled (9879047056694687/40000000000000000:ℚ) (1280904037543,1284839907169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/12848736000:ℚ) (13791693514477,13812525066393), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (193013151715389741/1000000000000000000:ℚ) (891623881535,894847453019)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071)⟩,⟨powerIntervalFromScaled (245012337119277249/1000000000000000000:ℚ) (1265965101297,1269877308306), powerIntervalFromScaled (347923733542412221/1000000000000000000:ℚ) (2119426465986,2124341178995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860)⟩,⟨powerIntervalFromScaled (116146331678687779/1000000000000000000:ℚ) (422708462845,424709698972), powerIntervalFromScaled (198188835480822751/1000000000000000000:ℚ) (926977971815,930275354922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (31832944913/25697472000:ℚ) (15778331143891,15812150184250)⟩,⟨powerIntervalFromScaled (89204886336077249/1000000000000000000:ℚ) (286822594362,288347405466), powerIntervalFromScaled (197674949360312221/1000000000000000000:ℚ) (923448113215,926738218689)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012)⟩,⟨powerIntervalFromScaled (16765267774934957/62500000000000000:ℚ) (1446221875396,1450402848002), powerIntervalFromScaled (187648375615298657/500000000000000000:ℚ) (2368922046301,2374020839201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860), powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086)⟩,⟨powerIntervalFromScaled (53588874231001343/500000000000000000:ℚ) (375625173620,377470045560), powerIntervalFromScaled (12049526034265043/62500000000000000:ℚ) (890125872527,893346270755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/25697472000:ℚ) (15778331143891,15812150184250), powerIntervalFromScaled (649651937/513949440:ℚ) (16472121053354,16510762436779)⟩,⟨powerIntervalFromScaled (7440598206722457/62500000000000000:ℚ) (438326010189,440377331442), powerIntervalFromScaled (116046816653648657/500000000000000000:ℚ) (1169102356242,1172854597389)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073)⟩,⟨powerIntervalFromScaled (29018878354520681/100000000000000000:ℚ) (1623371821315,1627784094062), powerIntervalFromScaled (200702366214857383/500000000000000000:ℚ) (2614995709013,2620237516132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384)⟩,⟨powerIntervalFromScaled (49926158619592617/500000000000000000:ℚ) (338511354632,340226781893), powerIntervalFromScaled (18905343971819319/100000000000000000:ℚ) (864874181436,868040515827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16472121053354,16510762436779), powerIntervalFromScaled (649651937/503872000:ℚ) (17181769602290,17225486487058)⟩,⟨powerIntervalFromScaled (14801643616650681/100000000000000000:ℚ) (603648457451,606183777074), powerIntervalFromScaled (132832314664107383/500000000000000000:ℚ) (1425830447792,1429982784771)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425)⟩,⟨powerIntervalFromScaled (332586185524898723/1000000000000000000:ℚ) (1983563403466,1988359720285), powerIntervalFromScaled (393477931016209283/1000000000000000000:ℚ) (2539464542615,2544666290243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13778764563956,13799515825099)⟩,⟨powerIntervalFromScaled (117312478116390717/1000000000000000000:ℚ) (428959813203,430981199248), powerIntervalFromScaled (165232414249501277/1000000000000000000:ℚ) (709584002566,712392266698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17181769602290,17225486487058), powerIntervalFromScaled (66914149511/51394944000:ℚ) (17542553669022,17588904444747)⟩,⟨powerIntervalFromScaled (197847451511598723/1000000000000000000:ℚ) (924632542273,927925091972), powerIntervalFromScaled (261626383848409283/1000000000000000000:ℚ) (1394095705813,1398202608160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166)⟩,⟨powerIntervalFromScaled (85759476211076073/250000000000000000:ℚ) (2075835178772,2080713364024), powerIntervalFromScaled (1582442282912817/3906250000000000:ℚ) (2650497477838,2655756982364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13778764563956,13799515825099), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824)⟩,⟨powerIntervalFromScaled (1801772198570607/15625000000000000:ℚ) (418261473088,420248291108), powerIntervalFromScaled (41052054686323927/250000000000000000:ℚ) (703130089803,705922441166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66914149511/51394944000:ℚ) (17542553669022,17588904444747), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409)⟩,⟨powerIntervalFromScaled (53042672940326073/250000000000000000:ℚ) (1024649300535,1028140336968), powerIntervalFromScaled (8663975532811911/31250000000000000:ℚ) (1518107404520,1522385936845)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073)⟩,⟨powerIntervalFromScaled (70632167805733157/200000000000000000:ℚ) (2166471973210,2171424606128), powerIntervalFromScaled (26025355055114149/62500000000000000:ℚ) (2759853079730,2765162674355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14240400639762,14264053841263)⟩,⟨powerIntervalFromScaled (7108511931198351/62500000000000000:ℚ) (409881788632,411841244830), powerIntervalFromScaled (32721167722506843/200000000000000000:ℚ) (699343033331,702126006101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409), powerIntervalFromScaled (4547563559/3426329600:ℚ) (18276066610957,18327879829906)⟩,⟨powerIntervalFromScaled (45253710027213157/200000000000000000:ℚ) (1126239766685,1129917446967), powerIntervalFromScaled (18290400497820399/62500000000000000:ℚ) (1643615008022,1648051809250)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857)⟩,⟨powerIntervalFromScaled (90738322783843119/250000000000000000:ℚ) (2255318556002,2260338664256), powerIntervalFromScaled (53422176178825069/125000000000000000:ℚ) (2867369472374,2872722002192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14240400639762,14264053841263), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360)⟩,⟨powerIntervalFromScaled (14072849114887431/125000000000000000:ℚ) (403788287148,405727685648), powerIntervalFromScaled (40856768678981881/250000000000000000:ℚ) (698220434532,701000621313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3426329600:ℚ) (18276066610957,18327879829906), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18648805448889,18703448162013)⟩,⟨powerIntervalFromScaled (60034880600893119/250000000000000000:ℚ) (1229140426612,1232993172582), powerIntervalFromScaled (38477784280775069/125000000000000000:ℚ) (1770375214057,1774957312661)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505)⟩,⟨powerIntervalFromScaled (23275850261859343/62500000000000000:ℚ) (2342227501133,2347308551085), powerIntervalFromScaled (438018564195909101/1000000000000000000:ℚ) (2972892087255,2978280898811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14710115336335,14736793833513)⟩,⟨powerIntervalFromScaled (111855185103290899/1000000000000000000:ℚ) (399959302178,401886026647), powerIntervalFromScaled (10229605449178157/62500000000000000:ℚ) (699769258594,702553288436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18648805448889,18703448162013), powerIntervalFromScaled (69512757259/51394944000:ℚ) (19025539104565,19083077449210)⟩,⟨powerIntervalFromScaled (15861383891440593/62500000000000000:ℚ) (1333107931084,1337124462919), powerIntervalFromScaled (322773176466409101/1000000000000000000:ℚ) (1898160153126,1902874984659)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203)⟩,⟨powerIntervalFromScaled (393749200143944877/1000000000000000000:ℚ) (2542037645482,2547240812462), powerIntervalFromScaled (431312721344520163/1000000000000000000:ℚ) (2906251794139,2911618356513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14710115336335,14736793833513), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14828808176657,14856262447807)⟩,⟨powerIntervalFromScaled (123553542495079837/1000000000000000000:ℚ) (462909551295,465038033878), powerIntervalFromScaled (152138356476155123/1000000000000000000:ℚ) (628511512243,631113225462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (19025539104565,19083077449210), powerIntervalFromScaled (27935033291/20557977600:ℚ) (19215405515415,19274416622009)⟩,⟨powerIntervalFromScaled (279404020346844877/1000000000000000000:ℚ) (1535493491529,1539794845864), powerIntervalFromScaled (318261874925120163/1000000000000000000:ℚ) (1859302977587,1863978848955)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606)⟩,⟨powerIntervalFromScaled (398344610206405591/1000000000000000000:ℚ) (2585753306323,2590979995983), powerIntervalFromScaled (109066657785871301/250000000000000000:ℚ) (2955435448206,2960818649229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14828808176657,14856262447807), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776)⟩,⟨powerIntervalFromScaled (30903998284878699/250000000000000000:ℚ) (463253421162,465382968948), powerIntervalFromScaled (152478113227494409/1000000000000000000:ℚ) (630575156655,633182313583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/20557977600:ℚ) (19215405515415,19274416622009), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458)⟩,⟨powerIntervalFromScaled (286181620648305591/1000000000000000000:ℚ) (1590537685446,1594909368915), powerIntervalFromScaled (81359201232171301/250000000000000000:ℚ) (1921223007770,1925960399545)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593)⟩,⟨powerIntervalFromScaled (402856222115538863/1000000000000000000:ℚ) (2628902772331,2634151597268), powerIntervalFromScaled (441136748428608923/1000000000000000000:ℚ) (3004043472421,3009441916231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776), powerIntervalFromScaled (48865293/40309760:ℚ) (15067712597032,15096741918968)⟩,⟨powerIntervalFromScaled (123786096033891077/1000000000000000000:ℚ) (464190466574,466322915101), powerIntervalFromScaled (152925041127261137/1000000000000000000:ℚ) (633293035586,635907346617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458), powerIntervalFromScaled (140974470329/102789888000:ℚ) (19598140534170,19660147344626)⟩,⟨powerIntervalFromScaled (292901486500238863/1000000000000000000:ℚ) (1645720649300,1650159980437), powerIntervalFromScaled (332554446531908923/1000000000000000000:ℚ) (1983285246443,1988081306916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680)⟩,⟨powerIntervalFromScaled (50910480156096709/125000000000000000:ℚ) (2671470090411,2676739715300), powerIntervalFromScaled (89184571842955599/200000000000000000:ℚ) (3052059145015,3057471492536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15067712597032,15096741918968), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15187924671066,15217753316061)⟩,⟨powerIntervalFromScaled (24812815789424401/200000000000000000:ℚ) (465723091820,467860278676), powerIntervalFromScaled (19184918423940791/125000000000000000:ℚ) (636669092505,639292265814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140974470329/102789888000:ℚ) (19598140534170,19660147344626), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19791010347155,19854540213955)⟩,⟨powerIntervalFromScaled (37445430790284209/125000000000000000:ℚ) (1701018044870,1705522389112), powerIntervalFromScaled (67922922168455599/200000000000000000:ℚ) (2045465561092,2050317491080)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21016616112496,21090028704038)⟩,⟨powerIntervalFromScaled (16465091004590889/40000000000000000:ℚ) (2713439696325,2718728837126), powerIntervalFromScaled (225312375930013397/500000000000000000:ℚ) (3099466124086,3104891092233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15187924671066,15217753316061), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15308643648981,15339279512867)⟩,⟨powerIntervalFromScaled (62225083628536603/500000000000000000:ℚ) (467854418750,469998182356), powerIntervalFromScaled (6165649482421111/40000000000000000:ℚ) (640707900959,643341641101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19791010347155,19854540213955), powerIntervalFromScaled (47424591401/34263296000:ℚ) (19984882495241,20049952297283)⟩,⟨powerIntervalFromScaled (12246693221934889/40000000000000000:ℚ) (1756406247773,1760973017992), powerIntervalFromScaled (173308555592263397/500000000000000000:ℚ) (2107740467301,2112645520492)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21016616112496,21090028704038), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494)⟩,⟨powerIntervalFromScaled (207943166653565411/500000000000000000:ℚ) (2754796405651,2760103828804), powerIntervalFromScaled (113810554253412721/250000000000000000:ℚ) (3146248439045,3151684799913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15308643648981,15339279512867), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337)⟩,⟨powerIntervalFromScaled (31236146000512279/250000000000000000:ℚ) (470588287746,472740466121), powerIntervalFromScaled (77455456522184589/500000000000000000:ℚ) (645414662724,648060669215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47424591401/34263296000:ℚ) (19984882495241,20049952297283), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865)⟩,⟨powerIntervalFromScaled (156356485790815411/500000000000000000:ℚ) (1811862308520,1816488965454), powerIntervalFromScaled (88390440762687721/250000000000000000:ℚ) (2170087095926,2175042579147)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21360853259863,21437103351545)⟩,⟨powerIntervalFromScaled (21003041373026059/50000000000000000:ℚ) (2795525405283,2800849926878), powerIntervalFromScaled (57471880946069063/125000000000000000:ℚ) (3192390482581,3197837062611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15551603295634,15583877376571)⟩,⟨powerIntervalFromScaled (15693443741105937/125000000000000000:ℚ) (473929256929,476091686430), powerIntervalFromScaled (7789428808413941/50000000000000000:ℚ) (650795204777,653455170650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865), powerIntervalFromScaled (8445475181/6046464000:ℚ) (20375636180493,20443836716397)⟩,⟨powerIntervalFromScaled (15960010187556059/50000000000000000:ℚ) (1867363916862,1872047969470), powerIntervalFromScaled (45056048006719063/125000000000000000:ℚ) (2232483162875,2237486436296)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21360853259863,21437103351545), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367)⟩,⟨powerIntervalFromScaled (212075285603699953/500000000000000000:ℚ) (2835612245413,2840952730354), powerIntervalFromScaled (92844607722572103/200000000000000000:ℚ) (3237877003041,3243332682187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15551603295634,15583877376571), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15673844451992,15706949576819)⟩,⟨powerIntervalFromScaled (25251856708387897/200000000000000000:ℚ) (477882599679,480057113716), powerIntervalFromScaled (78387212607750047/500000000000000000:ℚ) (656855975107,659531585441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6046464000:ℚ) (20375636180493,20443836716397), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20572518903655,20642310351035)⟩,⟨powerIntervalFromScaled (162814431635199953/500000000000000000:ℚ) (1922889369084,1927628374818), powerIntervalFromScaled (73455358775932103/200000000000000000:ℚ) (2294906941222,2299955418500)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21708058867556,21787197528826)⟩,⟨powerIntervalFromScaled (428155380136956277/1000000000000000000:ℚ) (2875042831990,2880398193140), powerIntervalFromScaled (468585987384682341/1000000000000000000:ℚ) (3282693097269,3288156808138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15673844451992,15706949576819), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15796593487484,15830537643491)⟩,⟨powerIntervalFromScaled (127080001148817659/1000000000000000000:ℚ) (482454300478,484642728205), powerIntervalFromScaled (157868656969143723/1000000000000000000:ℚ) (663604037415,666296967848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20572518903655,20642310351035), powerIntervalFromScaled (144872381951/102789888000:ℚ) (20770406333948,20841805797420)⟩,⟨powerIntervalFromScaled (331998788197156277/1000000000000000000:ℚ) (1978417537928,1983209102940), powerIntervalFromScaled (374046814244082341/1000000000000000000:ℚ) (2357337235451,2362428383818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21708058867556,21787197528826), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483)⟩,⟨powerIntervalFromScaled (86415014350830311/200000000000000000:ℚ) (2913803419596,2919172616914), powerIntervalFromScaled (472863693227270831/1000000000000000000:ℚ) (3326824203824,3332294930812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15796593487484,15830537643491), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160)⟩,⟨powerIntervalFromScaled (128009916905029169/1000000000000000000:ℚ) (487651049168,489855214129), powerIntervalFromScaled (31814293250609689/200000000000000000:ℚ) (671047064775,673758979978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (20770406333948,20841805797420), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693)⟩,⟨powerIntervalFromScaled (67661963678670311/200000000000000000:ℚ) (2033927844883,2038769624169), powerIntervalFromScaled (380758268848270831/1000000000000000000:ℚ) (2419753357600,2424884697905)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22058235858209,22140314437606)⟩,⟨powerIntervalFromScaled (435909465441224299/1000000000000000000:ℚ) (2951880604745,2957262644406), powerIntervalFromScaled (238527978772953021/500000000000000000:ℚ) (3370256096578,3375732874990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16043616162568,16079262433567)⟩,⟨powerIntervalFromScaled (64524621428996979/500000000000000000:ℚ) (493480233678,495701952427), powerIntervalFromScaled (160383045970975701/1000000000000000000:ℚ) (679193332285,681925884419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21169197662420,21243864695522)⟩,⟨powerIntervalFromScaled (344561795488124299/1000000000000000000:ℚ) (2089400234610,2094289932097), powerIntervalFromScaled (193705491668753021/500000000000000000:ℚ) (2482135105143,2487304211846)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22058235858209,22140314437606), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178)⟩,⟨powerIntervalFromScaled (21982919120969253/50000000000000000:ℚ) (2989261319550,2994655253056), powerIntervalFromScaled (481162583766068557/1000000000000000000:ℚ) (3412974878668,3418456793830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16043616162568,16079262433567), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16167890283595,16204399683631)⟩,⟨powerIntervalFromScaled (130198188988631443/1000000000000000000:ℚ) (499949931319,502191011999), powerIntervalFromScaled (8090179357235747/50000000000000000:ℚ) (688051708808,690806535937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21169197662420,21243864695522), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21370102728146,21446429426120)⟩,⟨powerIntervalFromScaled (17537728142024253/50000000000000000:ℚ) (2144815151283,2149750519868), powerIntervalFromScaled (394004785260268557/1000000000000000000:ℚ) (2544462740441,2549667241568)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22411387135345,22496457258907)⟩,⟨powerIntervalFromScaled (27707602857035269/62500000000000000:ℚ) (3025932825760,3031337749040), powerIntervalFromScaled (242591688646526631/500000000000000000:ℚ) (3454966976777,3460453163137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16167890283595,16204399683631), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16292673246635,16330053853449)⟩,⟨powerIntervalFromScaled (65728481626373369/500000000000000000:ℚ) (507068898739,509331139617), powerIntervalFromScaled (10208329934470981/62500000000000000:ℚ) (697631647835,700410372326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21370102728146,21446429426120), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21572014836139,21650018526265)⟩,⟨powerIntervalFromScaled (22305497843972769/62500000000000000:ℚ) (2200153516671,2205132358215), powerIntervalFromScaled (200269752014426631/500000000000000000:ℚ) (2606716971626,2611954548688)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22411387135345,22496457258907), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236)⟩,⟨powerIntervalFromScaled (55862385013884407/125000000000000000:ℚ) (3061882709120,3067297761621), powerIntervalFromScaled (244559072736411791/500000000000000000:ℚ) (3496219135733,3501708775949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16292673246635,16330053853449), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306)⟩,⟨powerIntervalFromScaled (66412885810088209/500000000000000000:ℚ) (514846560634,517131748594), powerIntervalFromScaled (20621538594990593/125000000000000000:ℚ) (707943177574,710747404447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21572014836139,21650018526265), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318)⟩,⟨powerIntervalFromScaled (45370231273809407/125000000000000000:ℚ) (2255396709805,2260416875081), powerIntervalFromScaled (203507485440511791/500000000000000000:ℚ) (2668878934786,2674147322663)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22767515583638,22855629153345)⟩,⟨powerIntervalFromScaled (225195256068702217/500000000000000000:ℚ) (3097098874065,3102523237829), powerIntervalFromScaled (4929666975528551/10000000000000000:ℚ) (3536718413390,3542210737409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16543766653307,16582913996679)⟩,⟨powerIntervalFromScaled (1343048181137449/10000000000000000:ℚ) (523292997343,525602906334), powerIntervalFromScaled (83360431082297783/500000000000000000:ℚ) (718996890309,721828205574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318), powerIntervalFromScaled (148770293573/102789888000:ℚ) (21978862489356,22060272366249)⟩,⟨powerIntervalFromScaled (184488032620002217/500000000000000000:ℚ) (2310526548069,2315585936675), powerIntervalFromScaled (4134310188432551/10000000000000000:ℚ) (2730930177354,2736227164147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22767515583638,22855629153345), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171)⟩,⟨powerIntervalFromScaled (453795770012929873/1000000000000000000:ℚ) (3131569538707,3137002437444), powerIntervalFromScaled (248364422323178971/500000000000000000:ℚ) (3576452175803,3581946459935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16543766653307,16582913996679), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16670077572354,16710120490239)⟩,⟨powerIntervalFromScaled (67947152423421029/500000000000000000:ℚ) (532418931418,534755320858), powerIntervalFromScaled (168579123020170127/1000000000000000000:ℚ) (730803931132,733663900077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (21978862489356,22060272366249), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22183799184289,22266938365650)⟩,⟨powerIntervalFromScaled (374930460584729873/1000000000000000000:ℚ) (2365525269602,2370621829841), powerIntervalFromScaled (209893741347128971/500000000000000000:ℚ) (2792852642567,2798176069422)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23126624069181,23217833261404)⟩,⟨powerIntervalFromScaled (57139335453034707/125000000000000000:ℚ) (3165283230098,3170723928244), powerIntervalFromScaled (500404399695339621/1000000000000000000:ℚ) (3615408092655,3620903658634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16670077572354,16710120490239), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16796898284252,16837844943863)⟩,⟨powerIntervalFromScaled (137594432058760379/1000000000000000000:ℚ) (542235713297,544600326427), powerIntervalFromScaled (21318409184315293/125000000000000000:ℚ) (743375986101,746266151559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22183799184289,22266938365650), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22389745220936,22474631253756)⟩,⟨powerIntervalFromScaled (47603110964872207/125000000000000000:ℚ) (2420375516896,2425507245620), powerIntervalFromScaled (426084198930539621/1000000000000000000:ℚ) (2854628654947,2859976415856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23126624069181,23217833261404), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506)⟩,⟨powerIntervalFromScaled (14385846390391283/31250000000000000:ℚ) (3198228779778,3203676581549), powerIntervalFromScaled (503993177435967881/1000000000000000000:ℚ) (3653574132943,3659070346976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16796898284252,16837844943863), powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634)⟩,⟨powerIntervalFromScaled (139405398151232119/1000000000000000000:ℚ) (552755306207,555149868401), powerIntervalFromScaled (2697273343755921/15625000000000000:ℚ) (756725269910,759647150491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22389745220936,22474631253756), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467)⟩,⟨powerIntervalFromScaled (6041549994812829/15625000000000000:ℚ) (2475060321471,2480225263901), powerIntervalFromScaled (432321005732067881/1000000000000000000:ℚ) (2916240906687,2921610948259)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23488715439734,23583072703712)⟩,⟨powerIntervalFromScaled (463492805742141371/1000000000000000000:ℚ) (3230395319568,3235849568005), powerIntervalFromScaled (507494994364388921/1000000000000000000:ℚ) (3690938560886,3696434832707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17052070029332,17094848762847)⟩,⟨powerIntervalFromScaled (141327399722111079/1000000000000000000:ℚ) (563990270392,566416487417), powerIntervalFromScaled (174813963426958629/1000000000000000000:ℚ) (770864513149,773819601439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22804667594928,22893100189363)⟩,⟨powerIntervalFromScaled (392433250958741371/1000000000000000000:ℚ) (2529563089566,2534759339081), powerIntervalFromScaled (438497742929488921/1000000000000000000:ℚ) (2977672444884,2983062766101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23488715439734,23583072703712), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23670880591865,23766831645045)⟩,⟨powerIntervalFromScaled (116637920517613689/250000000000000000:ℚ) (3261772277598,3267232353602), powerIntervalFromScaled (63863708588063683/125000000000000000:ℚ) (3727489932087,3732985713984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17052070029332,17094848762847), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17180421532068,17224128642017)⟩,⟨powerIntervalFromScaled (17920078949786317/125000000000000000:ℚ) (575953746795,578413303029), powerIntervalFromScaled (44278214742436311/250000000000000000:ℚ) (785806949210,788796709944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22804667594928,22893100189363), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724)⟩,⟨powerIntervalFromScaled (99536724397463689/250000000000000000:ℚ) (2583867588726,2589093286631), powerIntervalFromScaled (55576781496551183/125000000000000000:ℚ) (3038906659563,3044315311506)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23670880591865,23766831645045), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23853792524980,23951350581316)⟩,⟨powerIntervalFromScaled (58690443714956747/125000000000000000:ℚ) (3292349374588,3297814695947), powerIntervalFromScaled (128559255093626091/250000000000000000:ℚ) (3763217089868,3768711875718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17180421532068,17224128642017), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17309283766769,17353927508880)⟩,⟨powerIntervalFromScaled (36376321717273909/250000000000000000:ℚ) (588659440309,591153996908), powerIntervalFromScaled (22440294532505753/125000000000000000:ℚ) (801566300925,804592169128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23223634141134,23315684136551)⟩,⟨powerIntervalFromScaled (50474999625581747/125000000000000000:ℚ) (2637957935253,2643211270523), powerIntervalFromScaled (112667593974501091/250000000000000000:ℚ) (3099927272401,3105352357970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23853792524980,23951350581316), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140)⟩,⟨powerIntervalFromScaled (29525515402941433/62500000000000000:ℚ) (3322116620313,3327586640727), powerIntervalFromScaled (129369217739153937/250000000000000000:ℚ) (3798109161842,3803602486135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17309283766769,17353927508880), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402)⟩,⟨powerIntervalFromScaled (36940389229296063/250000000000000000:ℚ) (602121602692,604652795717), powerIntervalFromScaled (11377664335877317/62500000000000000:ℚ) (818156767006,821220146100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23223634141134,23315684136551), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577)⟩,⟨powerIntervalFromScaled (25587025503903933/62500000000000000:ℚ) (2691818582407,2697097791410), powerIntervalFromScaled (114166489825078937/250000000000000000:ℚ) (3160718326126,3166157999730)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24221858136764,24322669975940)⟩,⟨powerIntervalFromScaled (237602805749291349/500000000000000000:ℚ) (3351064310314,3356538518404), powerIntervalFromScaled (520629043666767079/1000000000000000000:ℚ) (3832155556673,3837646993520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17568541363292,17615083224781)⟩,⟨powerIntervalFromScaled (150129631449132921/1000000000000000000:ℚ) (616355015250,618924453749), powerIntervalFromScaled (92336925429958651/500000000000000000:ℚ) (835593008322,838695268218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23646649355649,23742388022294)⟩,⟨powerIntervalFromScaled (207461995506491349/500000000000000000:ℚ) (2745434309348,2750737675549), powerIntervalFromScaled (462600848302167079/1000000000000000000:ℚ) (3221264174540,3226716641779)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24221858136764,24322669975940), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24407012513993,24509471199953)⟩,⟨powerIntervalFromScaled (238957742790818809/500000000000000000:ℚ) (3379183022779,3384660941098), powerIntervalFromScaled (523693363324151681/1000000000000000000:ℚ) (3865345961003,3870835123148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17568541363292,17615083224781), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17698937188959,17746440581454)⟩,⟨powerIntervalFromScaled (152609698525748319/1000000000000000000:ℚ) (631374971399,633984235447), powerIntervalFromScaled (93708095882781191/500000000000000000:ℚ) (853890134114,857032609266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23646649355649,23742388022294), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964)⟩,⟨powerIntervalFromScaled (210197303735068809/500000000000000000:ℚ) (2798790210720,2804116064371), powerIntervalFromScaled (468474890525251681/1000000000000000000:ℚ) (3281549473090,3287012990417)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24407012513993,24509471199953), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708)⟩,⟨powerIntervalFromScaled (92896375057589451/200000000000000000:ℚ) (3240530270539,3245986450861), powerIntervalFromScaled (272751060985025553/500000000000000000:ℚ) (4104182836580,4109643300104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17698937188959,17746440581454), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651)⟩,⟨powerIntervalFromScaled (70981091567824447/500000000000000000:ℚ) (567716699362,570153341375), powerIntervalFromScaled (41265131443090549/200000000000000000:ℚ) (983438588329,986849695680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964), powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172)⟩,⟨powerIntervalFromScaled (81949656967109451/200000000000000000:ℚ) (2695257794650,2700538600773), powerIntervalFromScaled (247992101908225553/500000000000000000:ℚ) (3568576429341,3574070377559)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25155115264449,25264295151948)⟩,⟨powerIntervalFromScaled (117284235264806097/250000000000000000:ℚ) (3288366461006,3293831123219), powerIntervalFromScaled (551342436022323051/1000000000000000000:ℚ) (4168914869350,4174363928921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18225639386578,18277072553436)⟩,⟨powerIntervalFromScaled (147379823828876949/1000000000000000000:ℚ) (599837141862,602362149893), powerIntervalFromScaled (53173317233018903/250000000000000000:ℚ) (1028360001329,1031858111563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399)⟩,⟨powerIntervalFromScaled (105014411135906097/250000000000000000:ℚ) (2795494278050,2800818786917), powerIntervalFromScaled (507633368667423051/1000000000000000000:ℚ) (3692417509308,3697913771760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25155115264449,25264295151948), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773)⟩,⟨powerIntervalFromScaled (9468776095320879/20000000000000000:ℚ) (3332771706481,3338243311926), powerIntervalFromScaled (556828748919711177/1000000000000000000:ℚ) (4230017289651,4235454207786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18225639386578,18277072553436), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376)⟩,⟨powerIntervalFromScaled (153248278719988823/1000000000000000000:ℚ) (635261049006,637880529412), powerIntervalFromScaled (4390175660421121/20000000000000000:ℚ) (1077145548988,1080734824375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290)⟩,⟨powerIntervalFromScaled (8602404613512879/20000000000000000:ℚ) (2894451886660,2899814273061), powerIntervalFromScaled (519037007271411177/1000000000000000000:ℚ) (3814947951279,3820440398763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25915210922014,26031327704088)⟩,⟨powerIntervalFromScaled (7459160374724609/15625000000000000:ℚ) (3373685715939,3379162936461), powerIntervalFromScaled (561959724853733171/1000000000000000000:ℚ) (4287418635264,4292842946857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18760542790512,18816040610307)⟩,⟨powerIntervalFromScaled (159568984524366829/1000000000000000000:ℚ) (674133470575,676853221886), powerIntervalFromScaled (3543335847956641/15625000000000000:ℚ) (1129935001882,1133619204942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467)⟩,⟨powerIntervalFromScaled (3436992217995117/7812500000000000:ℚ) (2992025480303,2997420265486), powerIntervalFromScaled (530193960991633171/1000000000000000000:ℚ) (3936057484261,3941540385989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25915210922014,26031327704088), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834)⟩,⟨powerIntervalFromScaled (7515283384440713/15625000000000000:ℚ) (3411052500303,3416534201538), powerIntervalFromScaled (566734050716203821/1000000000000000000:ℚ) (4341051557661,4346463053419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18760542790512,18816040610307), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488)⟩,⟨powerIntervalFromScaled (166343354618396179/1000000000000000000:ℚ) (716605797450,719431274760), powerIntervalFromScaled (1831942785515581/7812500000000000:ℚ) (1186873535322,1190655995774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049)⟩,⟨powerIntervalFromScaled (14046904492515801/31250000000000000:ℚ) (3088114073658,3093536118905), powerIntervalFromScaled (541103092337703821/1000000000000000000:ℚ) (4055639703879,4061107720668)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26687321296746,26810592768220)⟩,⟨powerIntervalFromScaled (2421066300897527/5000000000000000:ℚ) (3444820321035,3450305545509), powerIntervalFromScaled (571150435341735229/1000000000000000000:ℚ) (4390852766812,4396251476509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19303661892904,19363360616740)⟩,⟨powerIntervalFromScaled (173572779806264771/1000000000000000000:ℚ) (762835219147,765771497756), powerIntervalFromScaled (1213277917409973/5000000000000000:ℚ) (1248111357691,1251994939111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049), powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155)⟩,⟨powerIntervalFromScaled (2294085239989527/5000000000000000:ℚ) (3182620627810,3188065127690), powerIntervalFromScaled (551763284235235229/1000000000000000000:ℚ) (4173591893665,4179040070879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26687321296746,26810592768220), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27077888746925,27204819886952)⟩,⟨powerIntervalFromScaled (487090491269613659/1000000000000000000:ℚ) (3474941647644,3480429597688), powerIntervalFromScaled (14380190219718239/25000000000000000:ℚ) (4436762983690,4442149159243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19303661892904,19363360616740), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591)⟩,⟨powerIntervalFromScaled (4531465726184261/25000000000000000:ℚ) (812984215861,816035954355), powerIntervalFromScaled (251275449114586341/1000000000000000000:ℚ) (1313803355576,1317790421866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396)⟩,⟨powerIntervalFromScaled (467882331971113659/1000000000000000000:ℚ) (3275451863054,3280914338396), powerIntervalFromScaled (14054335983328239/25000000000000000:ℚ) (4289814863314,4295238623596)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27077888746925,27204819886952), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (226204437346137231/500000000000000000:ℚ) (3117515595914,3122945083649), powerIntervalFromScaled (618940717916504643/1000000000000000000:ℚ) (4941191764877,4946395055246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (148774659326812769/500000000000000000:ℚ) (1684238312613,1688723216978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (219747998953987231/500000000000000000:ℚ) (2987639060505,2993032492392), powerIntervalFromScaled (618940717916504643/1000000000000000000:ℚ) (4941191764877,4946395055246)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T14Pack4Fast.wy smallRowParametersB3T14Pack4Fast.wz smallRowParametersB3T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6764123273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6491619273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-129059/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7917244273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6830044273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-7124/15625:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8103060273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7802564273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-61061/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7569550273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5523358273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-22751/100000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB3T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB3T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB3T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB3T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
