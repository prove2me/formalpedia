-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_2_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:40:58.532601+00:00
-- url     : https://prove2.me/submissions/8e74a3f6-7322-4678-b954-6af427fc5ffb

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

def smallRowParametersB8T2Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)]⟩,(5247069273129/8000000000000:ℚ),(3680109273129/8000000000000:ℚ),(275729/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (232871063/1606092000:ℚ) (145661837366,148502010276)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (334220379/1713164800:ℚ) (279005001699,283602236284)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (145661837366,148502010276), powerIntervalFromScaled (882523/3212184:ℚ) (590536986665,598215756045)⟩,⟨powerIntervalFromScaled (232776986439010057/500000000000000000:ℚ) (3278405840064,3283659994720), powerIntervalFromScaled (710251925073397333/1000000000000000000:ℚ) (6070898597904,6075250771350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (334220379/1713164800:ℚ) (279005001699,283602236284), powerIntervalFromScaled (16511195543/51394944000:ℚ) (831800717646,841299652418)⟩,⟨powerIntervalFromScaled (220622791620360057/500000000000000000:ℚ) (3031724377545,3036924291700), powerIntervalFromScaled (696917608640097333/1000000000000000000:ℚ) (5905359176143,5909827278480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293), powerIntervalFromScaled (1066432811/3212184000:ℚ) (893884597555,903795392965)⟩,⟨powerIntervalFromScaled (217498004593010057/500000000000000000:ℚ) (2969291457420,2974473161072), powerIntervalFromScaled (694627080340697333/1000000000000000000:ℚ) (5877068490695,5881555744147)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (590536986665,598215756045), powerIntervalFromScaled (1090913437/3212184000:ℚ) (939437364788,949637663649)⟩,⟨powerIntervalFromScaled (313978186583258537/500000000000000000:ℚ) (5072669527148,5077615665618), powerIntervalFromScaled (74877767858683311/100000000000000000:ℚ) (6557172368691,6561147173284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16511195543/51394944000:ℚ) (831800717646,841299652418), powerIntervalFromScaled (13168991753/34263296000:ℚ) (1231811399250,1243646594263)⟩,⟨powerIntervalFromScaled (299277740052558537/500000000000000000:ℚ) (4729973727846,4735061278437), powerIntervalFromScaled (72465130548873311/100000000000000000:ℚ) (6251267825942,6255486316834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (893884597555,903795392965), powerIntervalFromScaled (79676453/200761500:ℚ) (1321425054722,1333693520803)⟩,⟨powerIntervalFromScaled (294775393725558537/500000000000000000:ℚ) (4626533701669,4631657047711), powerIntervalFromScaled (71844291749783311/100000000000000000:ℚ) (6173296854024,6177574063047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (939437364788,949637663649), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (666969814713195661/1000000000000000000:ℚ) (5538867045587,5543567835362), powerIntervalFromScaled (786611387053602759/1000000000000000000:ℚ) (7046019167788,7049562415570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13168991753/34263296000:ℚ) (1231811399250,1243646594263), powerIntervalFromScaled (5748944929/12848736000:ℚ) (1718279292067,1732153911121)⟩,⟨powerIntervalFromScaled (632770329780395661/1000000000000000000:ℚ) (5129494833012,5134414248358), powerIntervalFromScaled (757373983607402759/1000000000000000000:ℚ) (6667271997119,6671154033201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1321425054722,1333693520803), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (620462098947395661/1000000000000000000:ℚ) (4984602299489,4989588044192), powerIntervalFromScaled (748412618060202759/1000000000000000000:ℚ) (6552509527304,6556488202515)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (561399637/1284873600:ℚ) (1631179182960,1644741130732)⟩,⟨powerIntervalFromScaled (89295256431861771/125000000000000000:ℚ) (6122213298825,6126528212640), powerIntervalFromScaled (193841377015614257/250000000000000000:ℚ) (6899559680662,6903237488206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5748944929/12848736000:ℚ) (1718279292067,1732153911121), powerIntervalFromScaled (32822567679/68526592000:ℚ) (1994740415256,2009477985785)⟩,⟨powerIntervalFromScaled (84736045743699271/125000000000000000:ℚ) (5671628871454,5676249273293), powerIntervalFromScaled (185325224536664257/250000000000000000:ℚ) (6461881475990,6465934431793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2136070538695,2151179775473)⟩,⟨powerIntervalFromScaled (82964773372599271/125000000000000000:ℚ) (5499521108709,5504244850266), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1631179182960,1644741130732), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1908153071074,1922640479829)⟩,⟨powerIntervalFromScaled (359616452806749461/500000000000000000:ℚ) (6183201194707,6187471022977), powerIntervalFromScaled (390049782049265701/500000000000000000:ℚ) (6961095217734,6964717027357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32822567679/68526592000:ℚ) (1994740415256,2009477985785), powerIntervalFromScaled (10495228721/20557977600:ℚ) (2293745484607,2309218943111)⟩,⟨powerIntervalFromScaled (340287529642649461/500000000000000000:ℚ) (5704448425078,5709048262933), powerIntervalFromScaled (371871720434465701/500000000000000000:ℚ) (6492963203104,6496990887880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2136070538695,2151179775473), powerIntervalFromScaled (845802061/1606092000:ℚ) (2455168600771,2470963544447)⟩,⟨powerIntervalFromScaled (332200299575849461/500000000000000000:ℚ) (5507771241309,5512490203667), powerIntervalFromScaled (364805214262515701/500000000000000000:ℚ) (6313769958162,6317940371694)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1908153071074,1922640479829), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2208876031505,2224159836663)⟩,⟨powerIntervalFromScaled (143854036628667449/200000000000000000:ℚ) (6183668678700,6187938158037), powerIntervalFromScaled (48752385331948651/62500000000000000:ℚ) (6960296027590,6963918569500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10495228721/20557977600:ℚ) (2293745484607,2309218943111), powerIntervalFromScaled (111436871383/205579776000:ℚ) (2615569494388,2631635754586)⟩,⟨powerIntervalFromScaled (135704518270207449/200000000000000000:ℚ) (5679370940671,5683986516010), powerIntervalFromScaled (46342432747367401/62500000000000000:ℚ) (6464145296452,6468196418884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2455168600771,2470963544447), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2798541110764,2814862058116)⟩,⟨powerIntervalFromScaled (132039992199607449/200000000000000000:ℚ) (5457048720637,5461796784250), powerIntervalFromScaled (45333538271342401/62500000000000000:ℚ) (6259893417756,6264105326874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2208876031505,2224159836663), powerIntervalFromScaled (429021187/803046000:ℚ) (2533651709910,2549585208540)⟩,⟨powerIntervalFromScaled (178618951772571751/250000000000000000:ℚ) (6123635462195,6127949334563), powerIntervalFromScaled (24224484762325529/31250000000000000:ℚ) (6897197445156,6900877386708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111436871383/205579776000:ℚ) (2615569494388,2631635754586), powerIntervalFromScaled (9826787963/17131648000:ℚ) (2960473988118,2976974572107)⟩,⟨powerIntervalFromScaled (167934217683396751/250000000000000000:ℚ) (5596709416190,5601375737151), powerIntervalFromScaled (11476783845408077/15625000000000000:ℚ) (6375765965303,6379887813755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2798541110764,2814862058116), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (162780174501371751/250000000000000000:ℚ) (5347922750715,5352731121666), powerIntervalFromScaled (11190890694820577/15625000000000000:ℚ) (6145416722624,6149714585486)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2533651709910,2549585208540), powerIntervalFromScaled (384895037/642436800:ℚ) (3256499854430,3273225637226)⟩,⟨powerIntervalFromScaled (133490248702278207/200000000000000000:ℚ) (5544700010134,5549397363141), powerIntervalFromScaled (786034877815516351/1000000000000000000:ℚ) (7038487563929,7042037838682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9826787963/17131648000:ℚ) (2960473988118,2976974572107), powerIntervalFromScaled (65445311951/102789888000:ℚ) (3720511463144,3737346509320)⟩,⟨powerIntervalFromScaled (124207831260398207/200000000000000000:ℚ) (4991366204156,4996348985624), powerIntervalFromScaled (743352649994716351/1000000000000000000:ℚ) (6487987178873,6492018923789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (527096249/803046000:ℚ) (3977016660416,3993796346001)⟩,⟨powerIntervalFromScaled (119078834526778207/200000000000000000:ℚ) (4693576796520,4698677316234), powerIntervalFromScaled (722753503159916351/1000000000000000000:ℚ) (6227400731069,6231637344721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3256499854430,3273225637226), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (314404506660920491/500000000000000000:ℚ) (5082719819631,5087661297983), powerIntervalFromScaled (747880052895085881/1000000000000000000:ℚ) (6545709055463,6549693367202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65445311951/102789888000:ℚ) (3720511463144,3737346509320), powerIntervalFromScaled (17982474031/25697472000:ℚ) (4575729031325,4592093347823)⟩,⟨powerIntervalFromScaled (289578886528320491/500000000000000000:ℚ) (4508043761178,4513204026463), powerIntervalFromScaled (701478892023685881/1000000000000000000:ℚ) (5961823383919,5966252682831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (3977016660416,3993796346001), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (273943112970870491/500000000000000000:ℚ) (4157416976396,4162659830319), powerIntervalFromScaled (675828372296485881/1000000000000000000:ℚ) (5646505196510,5651141156188)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (359902776986862769/500000000000000000:ℚ) (6190383796122,6194648257647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17982474031/25697472000:ℚ) (4575729031325,4592093347823), powerIntervalFromScaled (2038921517/2141456000:ℚ) (8981193726925,8985601428309)⟩,⟨powerIntervalFromScaled (174213850616631759/1000000000000000000:ℚ) (781547663338,784413556971), powerIntervalFromScaled (335058548433862769/500000000000000000:ℚ) (5577034258315,5581712400611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (319404634979762769/500000000000000000:ℚ) (5201061008528,5205945484323)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2038921517/2141456000:ℚ) (8981193726925,8985601428309), powerIntervalFromScaled (30951642377/25697472000:ℚ) (15001316986685,15029250427725)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150094017109/400000000000:ℚ) (2393479518544,2398398677931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (593439889017/1250000000000:ℚ) (3373315494098,3378583301389)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (527096249/401523000:ℚ) (18098030086144,18147345214437)⟩,⟨powerIntervalFromScaled (36368666908778207/200000000000000000:ℚ) (831972615950,834948451596), powerIntervalFromScaled (632884559781785881/1000000000000000000:ℚ) (5130845652380,5135764421445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30951642377/25697472000:ℚ) (15001316986685,15029250427725), powerIntervalFromScaled (22795956309/17131648000:ℚ) (18640085845971,18693408427988)⟩,⟨powerIntervalFromScaled (47905101180498207/200000000000000000:ℚ) (1243514178361,1247242054811), powerIntervalFromScaled (687490881136885881/1000000000000000000:ℚ) (5789202624986,5793748108187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19863153332764,19925782647897)⟩,⟨powerIntervalFromScaled (67677842837178207/200000000000000000:ℚ) (2058507845377,2063185166903), powerIntervalFromScaled (810728303127785881/1000000000000000000:ℚ) (7363342972888,7366579814838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (18098030086144,18147345214437), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (54157396642811771/125000000000000000:ℚ) (2952013244484,2957189576963), powerIntervalFromScaled (7589693034505601/7812500000000000:ℚ) (9586720011476,9587301028813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22795956309/17131648000:ℚ) (18640085845971,18693408427988), powerIntervalFromScaled (748724531/513949440:ℚ) (22709921357647,22795527526562)⟩,⟨powerIntervalFromScaled (60933093640649271/125000000000000000:ℚ) (3505886896504,3511167377305), powerIntervalFromScaled (3985327610160613/3906250000000000:ℚ) (10296234363479,10296666599708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19863153332764,19925782647897), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241)⟩,⟨powerIntervalFromScaled (76221437225561771/125000000000000000:ℚ) (4859817136743,4864855166996), powerIntervalFromScaled (36561829517781779/31250000000000000:ℚ) (12569249806810,12573383511498)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24463446988867,24564042592270)⟩,⟨powerIntervalFromScaled (773237269479695661/1000000000000000000:ℚ) (6871951854823,6875654530305), powerIntervalFromScaled (1081579382759402759/1000000000000000000:ℚ) (11210117918793,11211959475830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748724531/513949440:ℚ) (22709921357647,22795527526562), powerIntervalFromScaled (52076496791/34263296000:ℚ) (24908726188019,25013222417595)⟩,⟨powerIntervalFromScaled (821597856657195661/1000000000000000000:ℚ) (7507791209302,7510882023226), powerIntervalFromScaled (1126497365291902759/1000000000000000000:ℚ) (11894639038129,11897607042375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26534570692999,26653617290082)⟩,⟨powerIntervalFromScaled (970067273461095661/1000000000000000000:ℚ) (9566380649249,9566989610296), powerIntervalFromScaled (1290536852540602759/1000000000000000000:ℚ) (14499415889812,14507164170912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24463446988867,24564042592270), powerIntervalFromScaled (252516587/160609200:ℚ) (26817142046702,26938765346372)⟩,⟨powerIntervalFromScaled (456942419209058537/500000000000000000:ℚ) (8769034540672,8770688707422), powerIntervalFromScaled (124632791189053311/100000000000000000:ℚ) (13781612921578,13787970913695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52076496791/34263296000:ℚ) (24908726188019,25013222417595), powerIntervalFromScaled (81357037273/51394944000:ℚ) (27217918301779,27343219790495)⟩,⟨powerIntervalFromScaled (479206379166658537/500000000000000000:ℚ) (9399190894044,9400027190694), powerIntervalFromScaled (128677335630283311/100000000000000000:ℚ) (14437865792204,14445492815203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26534570692999,26653617290082), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28991874406278,29133779443324)⟩,⟨powerIntervalFromScaled (560498604415658537/500000000000000000:ℚ) (11810138810815,11812964623592), powerIntervalFromScaled (146582932158573311/100000000000000000:ℚ) (17455029051046,17469016414050)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26817142046702,26938765346372), powerIntervalFromScaled (10309053917/6424368000:ℚ) (28037979494747,28170891944492)⟩,⟨powerIntervalFromScaled (1103829026622359881/1000000000000000000:ℚ) (11547598565680,11549988177225), powerIntervalFromScaled (1286527303259197333/1000000000000000000:ℚ) (14433844577246,14441463691303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81357037273/51394944000:ℚ) (27217918301779,27343219790495), powerIntervalFromScaled (22127515551/13705318400:ℚ) (28414164137968,28550605300312)⟩,⟨powerIntervalFromScaled (1143906652130059881/1000000000000000000:ℚ) (12163342988065,12166768867051), powerIntervalFromScaled (1324498638841197333/1000000000000000000:ℚ) (15058537760179,15067404600598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28991874406278,29133779443324), powerIntervalFromScaled (10676873539/6424368000:ℚ) (30264802290598,30418933122067)⟩,⟨powerIntervalFromScaled (1321302262579959881/1000000000000000000:ℚ) (15005632811857,15014392513548), powerIntervalFromScaled (1511331421016697333/1000000000000000000:ℚ) (18249842603426,18265636415152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (28037979494747,28170891944492), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29288288357285,29433017581894)⟩,⟨powerIntervalFromScaled (1177861490665674001/1000000000000000000:ℚ) (12692797126569,12697150051630), powerIntervalFromScaled (1367308874753360869/1000000000000000000:ℚ) (15772705372999,15783044321775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22127515551/13705318400:ℚ) (28414164137968,28550605300312), powerIntervalFromScaled (169198658719/102789888000:ℚ) (29638308919320,29786390964900)⟩,⟨powerIntervalFromScaled (1215479954987774001/1000000000000000000:ℚ) (13287565769645,13292997994088), powerIntervalFromScaled (1402646213053960869/1000000000000000000:ℚ) (16369965059144,16381571013115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (30264802290598,30418933122067), powerIntervalFromScaled (1360657997/803046000:ℚ) (31567388162579,31734286339258)⟩,⟨powerIntervalFromScaled (1400543770250774001/1000000000000000000:ℚ) (16334235991949,16345765256900), powerIntervalFromScaled (1597435750489760869/1000000000000000000:ℚ) (19783849372607,19803268953244)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29288288357285,29433017581894), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30568174996146,30725256550739)⟩,⟨powerIntervalFromScaled (313048261329179767/250000000000000000:ℚ) (13876183959611,13882722101421), powerIntervalFromScaled (362113149975655251/250000000000000000:ℚ) (17154440784095,17167758439941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169198658719/102789888000:ℚ) (29638308919320,29786390964900), powerIntervalFromScaled (20287170683/12092928000:ℚ) (30890449985310,31050681387414)⟩,⟨powerIntervalFromScaled (321798775380054767/250000000000000000:ℚ) (14444759139671,14452399724288), powerIntervalFromScaled (370248770892530251/250000000000000000:ℚ) (17718705124076,17733286101144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31567388162579,31734286339258), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32899735398680,33079950217677)⟩,⟨powerIntervalFromScaled (370025756461529767/250000000000000000:ℚ) (17703161289871,17717707115409), powerIntervalFromScaled (420980491649105251/250000000000000000:ℚ) (21363151683147,21386483263257)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30568174996146,30725256550739), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31877744058664,32047721323156)⟩,⟨powerIntervalFromScaled (663406524048560057/500000000000000000:ℚ) (15096881209835,15105825867685), powerIntervalFromScaled (1529946199645242107/1000000000000000000:ℚ) (18578180263199,18594735008807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20287170683/12092928000:ℚ) (30890449985310,31050681387414), powerIntervalFromScaled (14640270241/8565824000:ℚ) (32170683157534,32343579559604)⟩,⟨powerIntervalFromScaled (679520273506760057/500000000000000000:ℚ) (15633964910981,15644014161009), powerIntervalFromScaled (1559532023290042107/1000000000000000000:ℚ) (19103790494395,19121580711189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32899735398680,33079950217677), powerIntervalFromScaled (226040897/128487360:ℚ) (34261945764880,34456034169900)⟩,⟨powerIntervalFromScaled (779984544175260057/500000000000000000:ℚ) (19111589616033,19129398323401), powerIntervalFromScaled (1770777484319642107/1000000000000000000:ℚ) (22986925177566,23014454445004)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31877744058664,32047721323156), powerIntervalFromScaled (2228523133/1284873600:ℚ) (33217098537849,33400522614760)⟩,⟨powerIntervalFromScaled (700855715545867077/500000000000000000:ℚ) (16354076284427,16365648120776), powerIntervalFromScaled (1611778070637501391/1000000000000000000:ℚ) (20043112804244,20063162494343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14640270241/8565824000:ℚ) (32170683157534,32343579559604), powerIntervalFromScaled (357851069957/205579776000:ℚ) (33479102791275,33665186916261)⟩,⟨powerIntervalFromScaled (715502670489367077/500000000000000000:ℚ) (16854284508963,16866940994785), powerIntervalFromScaled (1638244500787601391/1000000000000000000:ℚ) (20524309012605,20545540960194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (34261945764880,34456034169900), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35654119471336,35862645956018)⟩,⟨powerIntervalFromScaled (820065800856667077/500000000000000000:ℚ) (20558755560014,20580072768131), powerIntervalFromScaled (1857990404763301391/1000000000000000000:ℚ) (24654395862094,24686407927413)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (33217098537849,33400522614760), powerIntervalFromScaled (22493621767/12848736000:ℚ) (33897977055731,34088333588459)⟩,⟨powerIntervalFromScaled (376650673193201909/250000000000000000:ℚ) (18166727526503,18182330060584), powerIntervalFromScaled (1624393639700835531/1000000000000000000:ℚ) (20272034863373,20292644942628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357851069957/205579776000:ℚ) (33479102791275,33665186916261), powerIntervalFromScaled (240728908029/137053184000:ℚ) (34143911628380,34336787824166)⟩,⟨powerIntervalFromScaled (383200779528851909/250000000000000000:ℚ) (18628734374448,18645407027712), powerIntervalFromScaled (1649239063271535531/1000000000000000000:ℚ) (20725254599087,20746985088544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35654119471336,35862645956018), powerIntervalFromScaled (23229261011/12848736000:ℚ) (36361473480222,36577433023499)⟩,⟨powerIntervalFromScaled (437576196530376909/250000000000000000:ℚ) (22600835447709,22627351178943), powerIntervalFromScaled (1873303583204835531/1000000000000000000:ℚ) (24950932278534,24983758904594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (33897977055731,34088333588459), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34586339829339,34783769444803)⟩,⟨powerIntervalFromScaled (96560406441216933/62500000000000000:ℚ) (18844450684344,18861628669602), powerIntervalFromScaled (1664828844697490491/1000000000000000000:ℚ) (21011235825797,21033680665180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (240728908029/137053184000:ℚ) (34143911628380,34336787824166), powerIntervalFromScaled (36433565413/20557977600:ℚ) (34815801824397,35015603386849)⟩,⟨powerIntervalFromScaled (98097497520273183/62500000000000000:ℚ) (19282982973783,19301199184544), powerIntervalFromScaled (1688012238902090491/1000000000000000000:ℚ) (21438779719743,21462302959483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (36361473480222,36577433023499), powerIntervalFromScaled (2929706431/1606092000:ℚ) (37076355224208,37299891738395)⟩,⟨powerIntervalFromScaled (111957259094285683/62500000000000000:ℚ) (23376312425958,23404873355720), powerIntervalFromScaled (1916441074056690491/1000000000000000000:ℚ) (25792226602313,25827391656778)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34586339829339,34783769444803), powerIntervalFromScaled (22910402641/12848736000:ℚ) (35282199292392,35486843555494)⟩,⟨powerIntervalFromScaled (791698251552997933/500000000000000000:ℚ) (19531091846675,19549901844008), powerIntervalFromScaled (852670337798939859/500000000000000000:ℚ) (21760105244469,21784447072647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36433565413/20557977600:ℚ) (34815801824397,35015603386849), powerIntervalFromScaled (735155892433/411159552000:ℚ) (35494784782700,35701645868329)⟩,⟨powerIntervalFromScaled (803171351305897933/500000000000000000:ℚ) (19944734180431,19964544200225), powerIntervalFromScaled (863410453440689859/500000000000000000:ℚ) (22160491971398,22185863360447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (37076355224208,37299891738395), powerIntervalFromScaled (4729208377/2569747200:ℚ) (37798776814636,38030035129887)⟩,⟨powerIntervalFromScaled (916199021296447933/500000000000000000:ℚ) (24161294181975,24191963155251), powerIntervalFromScaled (979829916518589859/500000000000000000:ℚ) (26643822495554,26681394914774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (35282199292392,35486843555494), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35985567785366,36197569193175)⟩,⟨powerIntervalFromScaled (40547289824711059/25000000000000000:ℚ) (20226567973266,20247066454060), powerIntervalFromScaled (436481979868778127/250000000000000000:ℚ) (22518559562207,22544860532100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (735155892433/411159552000:ℚ) (35494784782700,35701645868329), powerIntervalFromScaled (123606746101/68526592000:ℚ) (36180871823751,36394927444534)⟩,⟨powerIntervalFromScaled (41078753550481059/25000000000000000:ℚ) (20613892677800,20635346531919), powerIntervalFromScaled (441415936152753127/250000000000000000:ℚ) (22890294396189,22917569111781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (37798776814636,38030035129887), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38528750274865,38767876133651)⟩,⟨powerIntervalFromScaled (46838733630321059/25000000000000000:ℚ) (24955700461767,24988540227305), powerIntervalFromScaled (500739653380678127/250000000000000000:ℚ) (27505638844042,27545687483091)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35985567785366,36197569193175), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36696457557033,36915959533055)⟩,⟨powerIntervalFromScaled (1660450699440790071/1000000000000000000:ℚ) (20930798470426,20953041815568), powerIntervalFromScaled (893294696464167129/500000000000000000:ℚ) (23286517590545,23314839777978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123606746101/68526592000:ℚ) (36180871823751,36394927444534), powerIntervalFromScaled (748125060779/411159552000:ℚ) (36874074186421,37095460204707)⟩,⟨powerIntervalFromScaled (1679981103279290071/1000000000000000000:ℚ) (21290365475378,21313512962207), powerIntervalFromScaled (902269730046767129/500000000000000000:ℚ) (23628092301952,23657325298461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38528750274865,38767876133651), powerIntervalFromScaled (24062822759/12848736000:ℚ) (39266287541675,39513427593348)⟩,⟨powerIntervalFromScaled (1914768948390690071/1000000000000000000:ℚ) (25759453141010,25794526350428), powerIntervalFromScaled (1023168099478817129/500000000000000000:ℚ) (28377596615011,28420190246394)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36696457557033,36915959533055), powerIntervalFromScaled (367743343/200761500:ℚ) (37414880765959,37642027654493)⟩,⟨powerIntervalFromScaled (1699072774805593181/1000000000000000000:ℚ) (21643705054087,21667749553050), powerIntervalFromScaled (1827323940909662883/1000000000000000000:ℚ) (24063900380888,24094305783323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748125060779/411159552000:ℚ) (36874074186421,37095460204707), powerIntervalFromScaled (94326205619/51394944000:ℚ) (37574403029286,37803256152769)⟩,⟨powerIntervalFromScaled (1716834437744393181/1000000000000000000:ℚ) (21974061787660,21998952478082), powerIntervalFromScaled (1843446790737262883/1000000000000000000:ℚ) (24373793147412,24405039155371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (39266287541675,39513427593348), powerIntervalFromScaled (6067803299/3212184000:ℚ) (40011400466640,40266702262073)⟩,⟨powerIntervalFromScaled (1956055773269793181/1000000000000000000:ℚ) (26572476116381,26609845323350), powerIntervalFromScaled (2089791401667662883/1000000000000000000:ℚ) (29259618753476,29304826065919)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (37414880765959,37642027654493), powerIntervalFromScaled (23743964389/12848736000:ℚ) (38140849481966,38375786542545)⟩,⟨powerIntervalFromScaled (1737756796040528271/1000000000000000000:ℚ) (22365211623529,22391113473535), powerIntervalFromScaled (467032608904307311/250000000000000000:ℚ) (24850631105467,24883181640821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94326205619/51394944000:ℚ) (37574403029286,37803256152769), powerIntervalFromScaled (2029584611/1096425472:ℚ) (38281869431890,38518327208656)⟩,⟨powerIntervalFromScaled (1753709022373228271/1000000000000000000:ℚ) (22664892922033,22691576158906), powerIntervalFromScaled (470596125557082311/250000000000000000:ℚ) (25127306435726,25160619960913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (40011400466640,40266702262073), powerIntervalFromScaled (24479603633/12848736000:ℚ) (40764100817465,41027712803770)⟩,⟨powerIntervalFromScaled (1997408766108628271/1000000000000000000:ℚ) (27394695204656,27434422864131), powerIntervalFromScaled (533330765434932311/250000000000000000:ℚ) (30151630085826,30199519683126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (38140849481966,38375786542545), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38874375687557,39117249089466)⟩,⟨powerIntervalFromScaled (1776501763779756541/1000000000000000000:ℚ) (23095244144746,23123059449992), powerIntervalFromScaled (954503887722870263/500000000000000000:ℚ) (25646634947077,25681392452606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2029584611/1096425472:ℚ) (38281869431890,38518327208656), powerIntervalFromScaled (383789406649/205579776000:ℚ) (38996484395977,39240685209616)⟩,⟨powerIntervalFromScaled (1790603758772156541/1000000000000000000:ℚ) (23362772174843,23391297072527), powerIntervalFromScaled (960675693730370263/500000000000000000:ℚ) (25888543615505,25923978938109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (40764100817465,41027712803770), powerIntervalFromScaled (2468799407/1284873600:ℚ) (41524400279293,41796471794612)⟩,⟨powerIntervalFromScaled (2038826897329656541/1000000000000000000:ℚ) (28226038048881,28268186516392), powerIntervalFromScaled (1088465022980170263/500000000000000000:ℚ) (31053557229981,31104197629929)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38874375687557,39117249089466), powerIntervalFromScaled (48113100089/25697472000:ℚ) (39243976569944,39490873238820)⟩,⟨powerIntervalFromScaled (1832667649993422763/1000000000000000000:ℚ) (24166472555094,24197155558152), powerIntervalFromScaled (1912399398259753797/1000000000000000000:ℚ) (25713032622915,25747975845399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383789406649/205579776000:ℚ) (38996484395977,39240685209616), powerIntervalFromScaled (513880736923/274106368000:ℚ) (39356476005645,39604600491344)⟩,⟨powerIntervalFromScaled (1844878520835422763/1000000000000000000:ℚ) (24401372065744,24432693159783), powerIntervalFromScaled (1923772123512153797/1000000000000000000:ℚ) (25936068350780,25971637219581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (41524400279293,41796471794612), powerIntervalFromScaled (49584378577/25697472000:ℚ) (41907403306179,42183760864850)⟩,⟨powerIntervalFromScaled (2097670109167022763/1000000000000000000:ℚ) (29420438982030,29466127018154), powerIntervalFromScaled (2181688160862753797/1000000000000000000:ℚ) (31152472868248,31203417271923)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (39243976569944,39490873238820), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39615471279303,39866428096182)⟩,⟨powerIntervalFromScaled (1852266789682498077/1000000000000000000:ℚ) (24543844993416,24575554697491), powerIntervalFromScaled (241588194585219447/125000000000000000:ℚ) (26111688882509,26147752338903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513880736923/274106368000:ℚ) (39356476005645,39604600491344), powerIntervalFromScaled (774063397471/411159552000:ℚ) (39718258846693,39970341911487)⟩,⟨powerIntervalFromScaled (1863516733252598077/1000000000000000000:ℚ) (24761283830654,24793588918711), powerIntervalFromScaled (242887117276531947/125000000000000000:ℚ) (26316437695637,26353079921243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (41907403306179,42183760864850), powerIntervalFromScaled (24896384507/12848736000:ℚ) (42292310455980,42572991724351)⟩,⟨powerIntervalFromScaled (2118609463305998077/1000000000000000000:ℚ) (29849193469763,29896169315906), powerIntervalFromScaled (275420239937331947/125000000000000000:ℚ) (31604290120991,31656628862432)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39615471279303,39866428096182), powerIntervalFromScaled (48529880963/25697472000:ℚ) (39988861289502,40243915247632)⟩,⟨powerIntervalFromScaled (1871880830774589053/1000000000000000000:ℚ) (24923334177848,24956084778832), powerIntervalFromScaled (976514303262808497/500000000000000000:ℚ) (26512596338053,26549795205693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (774063397471/411159552000:ℚ) (39718258846693,39970341911487), powerIntervalFromScaled (310922275823/164463820800:ℚ) (40081834272988,40337910927006)⟩,⟨powerIntervalFromScaled (1882159587513589053/1000000000000000000:ℚ) (25122933327882,25156234759017), powerIntervalFromScaled (981214087231508497/500000000000000000:ℚ) (26698665605421,26736394418798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (42292310455980,42572991724351), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42679123166681,42964165921047)⟩,⟨powerIntervalFromScaled (2139564748442289053/1000000000000000000:ℚ) (30280215751351,30328495172448), powerIntervalFromScaled (1112526836933558497/500000000000000000:ℚ) (32058519035959,32112268949506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (39988861289502,40243915247632), powerIntervalFromScaled (243691357/128487360:ℚ) (40364148069205,40623336273721)⟩,⟨powerIntervalFromScaled (189150965541602663/100000000000000000:ℚ) (25304931524307,25338737206123), powerIntervalFromScaled (98668421023440433/50000000000000000:ℚ) (26915746350050,26954095795888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310922275823/164463820800:ℚ) (40081834272988,40337910927006), powerIntervalFromScaled (65045665137/34263296000:ℚ) (40447203633757,40707308989931)⟩,⟨powerIntervalFromScaled (190080695376462663/100000000000000000:ℚ) (25486310357366,25520620451734), powerIntervalFromScaled (99088284604490433/50000000000000000:ℚ) (27082741717247,27121570321077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42679123166681,42964165921047), powerIntervalFromScaled (784524217/401523000:ℚ) (43067842871340,43357284997631)⟩,⟨powerIntervalFromScaled (216053584313392663/100000000000000000:ℚ) (30713497369768,30763096117999), powerIntervalFromScaled (112338164642990433/50000000000000000:ℚ) (32515151089622,32570328998563)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (40364148069205,40623336273721), powerIntervalFromScaled (48946661837/25697472000:ℚ) (40741333081914,41004692749511)⟩,⟨powerIntervalFromScaled (477788286763574851/250000000000000000:ℚ) (25688628554487,25723503489046), powerIntervalFromScaled (996862436296248209/500000000000000000:ℚ) (27321130383277,27360645563819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65045665137/34263296000:ℚ) (40447203633757,40707308989931), powerIntervalFromScaled (1567580547461/822319104000:ℚ) (40814368273616,41078537547389)⟩,⟨powerIntervalFromScaled (479864675877374851/250000000000000000:ℚ) (25851404822437,25886735871270), powerIntervalFromScaled (1000554676190148209/500000000000000000:ℚ) (27468655770372,27508597339012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (43067842871340,43357284997631), powerIntervalFromScaled (2016717613/1027898880:ℚ) (43458470998126,43752350491595)⟩,⟨powerIntervalFromScaled (545380656816949851/250000000000000000:ℚ) (31149029963218,31199963777975), powerIntervalFromScaled (1134245323400448209/500000000000000000:ℚ) (32974177852600,33030800569121)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (40741333081914,41004692749511), powerIntervalFromScaled (24577526137/12848736000:ℚ) (41120417786011,41387986244616)⟩,⟨powerIntervalFromScaled (965405595207256227/500000000000000000:ℚ) (26074416893279,26110375240451), powerIntervalFromScaled (251762229794441503/125000000000000000:ℚ) (27728740004256,27769436065517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1567580547461/822319104000:ℚ) (40814368273616,41078537547389), powerIntervalFromScaled (787032565817/411159552000:ℚ) (41183329532612,41451598041649)⟩,⟨powerIntervalFromScaled (969057354792356227/500000000000000000:ℚ) (26218206727465,26254570993057), powerIntervalFromScaled (252557377257354003/125000000000000000:ℚ) (27856397603923,27897465283368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (43458470998126,43752350491595), powerIntervalFromScaled (25313165381/12848736000:ℚ) (43851008970357,44149363935274)⟩,⟨powerIntervalFromScaled (1101262491017856227/500000000000000000:ℚ) (31586805262994,31639089870849), powerIntervalFromScaled (286279450927666503/125000000000000000:ℚ) (33435590987578,33493675312707)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (41120417786011,41387986244616), powerIntervalFromScaled (49363442711/25697472000:ℚ) (41501403634791,41773218323250)⟩,⟨powerIntervalFromScaled (1950483671477086627/1000000000000000000:ℚ) (26462288266303,26499344173878), powerIntervalFromScaled (2034487194570948127/1000000000000000000:ℚ) (28138566878866,28180458956310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (787032565817/411159552000:ℚ) (41183329532612,41451598041649), powerIntervalFromScaled (526849905269/274106368000:ℚ) (41554088746251,41826491910156)⟩,⟨powerIntervalFromScaled (1956774846137186627/1000000000000000000:ℚ) (26586706175626,26624115891316), powerIntervalFromScaled (2039814553261548127/1000000000000000000:ℚ) (28245957154691,28288164062541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (43851008970357,44149363935274), powerIntervalFromScaled (50834721199/25697472000:ℚ) (44245458206533,44548326855879)⟩,⟨powerIntervalFromScaled (2223542789911686627/1000000000000000000:ℚ) (32026815091428,32080466206096), powerIntervalFromScaled (2311998047833848127/1000000000000000000:ℚ) (33899382247281,33958944970839)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (41501403634791,41773218323250), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41884292076510,42160390544263)⟩,⟨powerIntervalFromScaled (492542619363554879/250000000000000000:ℚ) (26852234497482,26890402101142), powerIntervalFromScaled (2054892819380463867/1000000000000000000:ℚ) (28550602769970,28593705988464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526849905269/274106368000:ℚ) (41554088746251,41826491910156), powerIntervalFromScaled (79351714999/41115955200:ℚ) (41926647245539,42203220585566)⟩,⟨powerIntervalFromScaled (493859747150054879/250000000000000000:ℚ) (26956893366693,26995360736853), powerIntervalFromScaled (2059175823510763867/1000000000000000000:ℚ) (28637324454984,28680683680409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (44245458206533,44548326855879), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44641820120376,44949240775538)⟩,⟨powerIntervalFromScaled (561143983657104879/250000000000000000:ℚ) (32469051359867,32524084682179), powerIntervalFromScaled (2333777842507963867/1000000000000000000:ℚ) (34365543472508,34426601373055)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41884292076510,42160390544263), powerIntervalFromScaled (9956044717/5139494400:ℚ) (42269084554417,42549504461184)⟩,⟨powerIntervalFromScaled (1989871496769763511/1000000000000000000:ℚ) (27244247506759,27283540930043), powerIntervalFromScaled (2075314592232171391/1000000000000000000:ℚ) (28964839535179,29009169008943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79351714999/41115955200:ℚ) (41926647245539,42203220585566), powerIntervalFromScaled (1593518884153/822319104000:ℚ) (42301006357009,42581785495779)⟩,⟨powerIntervalFromScaled (1994107013672663511/1000000000000000000:ℚ) (27328758594956,27368295794972), powerIntervalFromScaled (2078542695691671391/1000000000000000000:ℚ) (29030489630575,29075014234282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44641820120376,44949240775538), powerIntervalFromScaled (51251502073/25697472000:ℚ) (45040096120863,45352107211333)⟩,⟨powerIntervalFromScaled (2265624301156363511/1000000000000000000:ℚ) (32913506066763,32969937284632), powerIntervalFromScaled (2355574867247071391/1000000000000000000:ℚ) (34834066590249,34896636435039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (42269084554417,42549504461184), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42655782506794,42940561622260)⟩,⟨powerIntervalFromScaled (1004793309518300849/500000000000000000:ℚ) (27638319307828,27678752662101), powerIntervalFromScaled (2095752393856469141/1000000000000000000:ℚ) (29381269124645,29426839957203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593518884153/822319104000:ℚ) (42301006357009,42581785495779), powerIntervalFromScaled (15686308513/8061952000:ℚ) (42677167402757,42962188063981)⟩,⟨powerIntervalFromScaled (1006389399647900849/500000000000000000:ℚ) (27702292247141,27742911423408), powerIntervalFromScaled (2097915038028569141/1000000000000000000:ℚ) (29425442898690,29471145912892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (45040096120863,45352107211333), powerIntervalFromScaled (5145989251/2569747200:ℚ) (45440287612261,45756927675337)⟩,⟨powerIntervalFromScaled (1143343887840600849/500000000000000000:ℚ) (33360171295774,33418016084169), powerIntervalFromScaled (2377388999164169141/1000000000000000000:ℚ) (35304943611823,35369042156755)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42655782506794,42940561622260), powerIntervalFromScaled (50197004459/25697472000:ℚ) (43044387366996,43333563570499)⟩,⟨powerIntervalFromScaled (405863147007257951/200000000000000000:ℚ) (28034442005973,28076029390398), powerIntervalFromScaled (2116206106244988829/1000000000000000000:ℚ) (29799883578970,29846710863106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15686308513/8061952000:ℚ) (42677167402757,42962188063981), powerIntervalFromScaled (1606488052499/822319104000:ℚ) (43055131700476,43344429708673)⟩,⟨powerIntervalFromScaled (406290844926517951/200000000000000000:ℚ) (28077484800446,28119198070352), powerIntervalFromScaled (2117292720062388829/1000000000000000000:ℚ) (29822174566083,29869068994469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (45440287612261,45756927675337), powerIntervalFromScaled (51668282947/25697472000:ℚ) (45842395994165,46163703674654)⟩,⟨powerIntervalFromScaled (461553249116597951/200000000000000000:ℚ) (33809039213948,33868313234863), powerIntervalFromScaled (2399220116660488829/1000000000000000000:ℚ) (35778166631128,35843810620697)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (43044387366996,43333563570499), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1024529368349687231/500000000000000000:ℚ) (28432607795986,28475363297497), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606488052499/822319104000:ℚ) (43055131700476,43344429708673), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1025066585023687231/500000000000000000:ℚ) (28454326820627,28497146272544), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (45842395994165,46163703674654), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46246422661527,46572436711448)⟩,⟨powerIntervalFromScaled (1164429799708137231/500000000000000000:ℚ) (34260102069975,34320820972403), powerIntervalFromScaled (2421068099402007491/1000000000000000000:ℚ) (36253727822875,36320933990129)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T2Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T2Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (739617643/2141456000:ℚ) (974704237354,985121671239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (7588043039/25697472000:ℚ) (691551059381,700038389680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (974704237354,985121671239), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1832854418566,1847109675806)⟩,⟨powerIntervalFromScaled (170332290450960057/500000000000000000:ℚ) (2078729956735,2083423981253), powerIntervalFromScaled (627347685074597333/1000000000000000000:ℚ) (5065498589450,5070448035472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7588043039/25697472000:ℚ) (691551059381,700038389680), powerIntervalFromScaled (21292850629/51394944000:ℚ) (1451832013593,1464681629290)⟩,⟨powerIntervalFromScaled (189453692776760057/500000000000000000:ℚ) (2427725704463,2432665621733), powerIntervalFromScaled (655663002871897333/1000000000000000000:ℚ) (5402431220266,5407209863105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1535490146331,1548683961643)⟩,⟨powerIntervalFromScaled (185253576159110057/500000000000000000:ℚ) (2349615884193,2354507426413), powerIntervalFromScaled (651939333665597333/1000000000000000000:ℚ) (5357733678938,5362536757759)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1832854418566,1847109675806), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2373367516783,2389005825245)⟩,⟨powerIntervalFromScaled (242009778503458537/500000000000000000:ℚ) (3469801349587,3475079105443), powerIntervalFromScaled (62454593539673311/100000000000000000:ℚ) (5032532425573,5037496889266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21292850629/51394944000:ℚ) (1451832013593,1464681629290), powerIntervalFromScaled (48702465809/102789888000:ℚ) (1947893554073,1962497964034)⟩,⟨powerIntervalFromScaled (263335171564008537/500000000000000000:ℚ) (3924681315465,3929955747893), powerIntervalFromScaled (66264817589403311/100000000000000000:ℚ) (5486592868922,5491324063913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1535490146331,1548683961643), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2062431627947,2077352739397)⟩,⟨powerIntervalFromScaled (257592432795858537/500000000000000000:ℚ) (3800459216829,3805742464683), powerIntervalFromScaled (65428236262023311/100000000000000000:ℚ) (5385844907640,5390632680321)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2373367516783,2389005825245), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2672257247088,2688408487128)⟩,⟨powerIntervalFromScaled (537144872179695661/1000000000000000000:ℚ) (4039058704782,4044320023587), powerIntervalFromScaled (608128941805333969/1000000000000000000:ℚ) (4840732887208,4845778511294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48702465809/102789888000:ℚ) (1947893554073,1962497964034), powerIntervalFromScaled (103521696169/205579776000:ℚ) (2225828349247,2241151211620)⟩,⟨powerIntervalFromScaled (581870599730495661/1000000000000000000:ℚ) (4538879179181,4544030262372), powerIntervalFromScaled (650676338076333969/1000000000000000000:ℚ) (5342599693338,5347410924803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2062431627947,2077352739397), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2357788835008,2373395864094)⟩,⟨powerIntervalFromScaled (568646134483095661/1000000000000000000:ℚ) (4389189534083,4394382340128), powerIntervalFromScaled (639222530688933969/1000000000000000000:ℚ) (5205969860428,5210851887639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2672257247088,2688408487128), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (542971651286604321/1000000000000000000:ℚ) (4103130219969,4108382152105), powerIntervalFromScaled (613329398823602759/1000000000000000000:ℚ) (4901235935213,4906257114970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103521696169/205579776000:ℚ) (2225828349247,2241151211620), powerIntervalFromScaled (1370480759/2569747200:ℚ) (2524014031752,2539931121915)⟩,⟨powerIntervalFromScaled (589681791281904321/1000000000000000000:ℚ) (4628033425390,4633156275992), powerIntervalFromScaled (657972288607702759/1000000000000000000:ℚ) (5430209626949,5434972815747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2357788835008,2373395864094), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627)⟩,⟨powerIntervalFromScaled (574585358610704321/1000000000000000000:ℚ) (4456221160457,4461396174274), powerIntervalFromScaled (644776240031602759/1000000000000000000:ℚ) (5272079769822,5276928176097)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3328295152644,3345056579306)⟩,⟨powerIntervalFromScaled (68041313324686771/125000000000000000:ℚ) (4118117785224,4123367313503), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1370480759/2569747200:ℚ) (2524014031752,2539931121915), powerIntervalFromScaled (115755225271/205579776000:ℚ) (2842672793321,2859046842086)⟩,⟨powerIntervalFromScaled (74116435039936771/125000000000000000:ℚ) (4665284537841,4670394859082), powerIntervalFromScaled (165181856044539257/250000000000000000:ℚ) (5463409710087,5468154161157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3013524666221,3030075184672)⟩,⟨powerIntervalFromScaled (71978580757611771/125000000000000000:ℚ) (4470293611731,4475464705723), powerIntervalFromScaled (161413691528389257/250000000000000000:ℚ) (5282561522271,5287404488275)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3328295152644,3345056579306), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3685815657514,3702652111897)⟩,⟨powerIntervalFromScaled (270615871203349461/500000000000000000:ℚ) (4083964912765,4089219804274), powerIntervalFromScaled (305193983565065701/500000000000000000:ℚ) (4866985757058,4872020907024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115755225271/205579776000:ℚ) (2842672793321,2859046842086), powerIntervalFromScaled (60935994911/102789888000:ℚ) (3182016992238,3198698151407)⟩,⟨powerIntervalFromScaled (295813569227849461/500000000000000000:ℚ) (4650321615428,4655437020925), powerIntervalFromScaled (329475101531215701/500000000000000000:ℚ) (5441986458505,5446743033848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3013524666221,3030075184672), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3374368150082,3391148713666)⟩,⟨powerIntervalFromScaled (286191041114899461/500000000000000000:ℚ) (4431317143778,4436498938035), powerIntervalFromScaled (320932507886215701/500000000000000000:ℚ) (5237392597977,5242258794113)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3685815657514,3702652111897), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4063240123321,4079983988503)⟩,⟨powerIntervalFromScaled (106737553591867449/200000000000000000:ℚ) (4001194440818,4006460622329), powerIntervalFromScaled (37641994166698651/62500000000000000:ℚ) (4772874769704,4777946517634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60935994911/102789888000:ℚ) (3182016992238,3198698151407), powerIntervalFromScaled (127988754373/205579776000:ℚ) (3542250076082,3559076344954)⟩,⟨powerIntervalFromScaled (117155706462847449/200000000000000000:ℚ) (4583414805455,4588552096663), powerIntervalFromScaled (40790735824673651/62500000000000000:ℚ) (5366276501570,5371074951292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3374368150082,3391148713666), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3757488658209,3774320577648)⟩,⟨powerIntervalFromScaled (112850821808967449/200000000000000000:ℚ) (4339825958075,4345030928339), powerIntervalFromScaled (39588541088148651/62500000000000000:ℚ) (5137139411611,5142055162786)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4063240123321,4079983988503), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4460737655958,4477211030686)⟩,⟨powerIntervalFromScaled (130428306218921751/250000000000000000:ℚ) (3870913141446,3876192093137), powerIntervalFromScaled (18429596975400529/31250000000000000:ℚ) (4628781169415,4633903772736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127988754373/205579776000:ℚ) (3542250076082,3559076344954), powerIntervalFromScaled (33526379731/51394944000:ℚ) (3923567376597,3940364994417)⟩,⟨powerIntervalFromScaled (143849457125646751/250000000000000000:ℚ) (4465415718802,4470588178723), powerIntervalFromScaled (5014422718255601/7812500000000000:ℚ) (5237167546983,5242033857465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3757488658209,3774320577648), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4163095080558,4179787037507)⟩,⟨powerIntervalFromScaled (137863906048396751/250000000000000000:ℚ) (4196985197754,4202220792815), powerIntervalFromScaled (19385070303875529/31250000000000000:ℚ) (4982963508798,4987949969466)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4460737655958,4477211030686), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5316599452766,5331958435650)⟩,⟨powerIntervalFromScaled (92315592733798207/200000000000000000:ℚ) (3237643619369,3242890705673), powerIntervalFromScaled (593326283210716351/1000000000000000000:ℚ) (4669816548161,4674925315866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33526379731/51394944000:ℚ) (3923567376597,3940364994417), powerIntervalFromScaled (73169524013/102789888000:ℚ) (4750199427810,4766373207468)⟩,⟨powerIntervalFromScaled (103627297297438207/200000000000000000:ℚ) (3832262642612,3837544181287), powerIntervalFromScaled (647043311146816351/1000000000000000000:ℚ) (5299141688525,5303975988113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4163095080558,4179787037507), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5042562063833,5058351549936)⟩,⟨powerIntervalFromScaled (97787730448078207/200000000000000000:ℚ) (3521360631644,3526642117205), powerIntervalFromScaled (623090540750716351/1000000000000000000:ℚ) (5015434582994,5020406713641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5316599452766,5331958435650), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325)⟩,⟨powerIntervalFromScaled (205780525553220491/500000000000000000:ℚ) (2738856339444,2743954184434), powerIntervalFromScaled (541870093061485881/1000000000000000000:ℚ) (4090993145254,4096246966474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73169524013/102789888000:ℚ) (4750199427810,4766373207468), powerIntervalFromScaled (19821572141/25697472000:ℚ) (5663337635106,5678059995737)⟩,⟨powerIntervalFromScaled (235280554132620491/500000000000000000:ℚ) (3329966749481,3335228803490), powerIntervalFromScaled (598510095557085881/1000000000000000000:ℚ) (4729450578839,4734538318696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5042562063833,5058351549936), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084)⟩,⟨powerIntervalFromScaled (217769976765270491/500000000000000000:ℚ) (2974709184943,2979892542991), powerIntervalFromScaled (569273831954785881/1000000000000000000:ℚ) (4396258781248,4401449779832)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251112795010462769/500000000000000000:ℚ) (3661815592277,3667101784311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19821572141/25697472000:ℚ) (5663337635106,5678059995737), powerIntervalFromScaled (6484584173/6424368000:ℚ) (10205463962762,10206416119222)⟩,⟨powerIntervalFromScaled (52132381525331759/1000000000000000000:ℚ) (134469811646,135304403965), powerIntervalFromScaled (280678118244812769/500000000000000000:ℚ) (4307352005876,4312564539413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263130394975812769/500000000000000000:ℚ) (3920230198747,3925505045649)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16805508080725,16845574584569)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5568674584569/10000000000000:ℚ) (4257201862335,4262425384514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/6424368000:ℚ) (10205463962762,10206416119222), powerIntervalFromScaled (32055101243/25697472000:ℚ) (16191784608933,16227618362564)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1237679590641/2500000000000:ℚ) (3585979245139,3591263876193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17221530983629,17264525844403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5987625844403/10000000000000:ℚ) (4732361256515,4737447942287)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16805508080725,16845574584569), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20318351341022,20384534491689)⟩,⟨powerIntervalFromScaled (83988923061298207/200000000000000000:ℚ) (2820618293696,2825748964890), powerIntervalFromScaled (856603487506985881/1000000000000000000:ℚ) (7978934531304,7981521730914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32055101243/25697472000:ℚ) (16191784608933,16227618362564), powerIntervalFromScaled (4130998061/3023232000:ℚ) (19750225718618,19811980805332)⟩,⟨powerIntervalFromScaled (71714453625458207/200000000000000000:ℚ) (2240031279816,2244848635018), powerIntervalFromScaled (799348118871285881/1000000000000000000:ℚ) (7213057992347,7216442446923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17221530983629,17264525844403), powerIntervalFromScaled (12041662493/8565824000:ℚ) (21011628912226,21083314885997)⟩,⟨powerIntervalFromScaled (92309381119378207/200000000000000000:ℚ) (3237325842419,3242572870735), powerIntervalFromScaled (926481526937785881/1000000000000000000:ℚ) (8945904774198,8947335745687)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20318351341022,20384534491689), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22210717550010,22292168954043)⟩,⟨powerIntervalFromScaled (143628260182367449/200000000000000000:ℚ) (6169516705039,6173796725034), powerIntervalFromScaled (30309625342163029/31250000000000000:ℚ) (9564089709658,9564701814283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4130998061/3023232000:ℚ) (19750225718618,19811980805332), powerIntervalFromScaled (1172565589/822319104:ℚ) (21673594704886,21750633746229)⟩,⟨powerIntervalFromScaled (132265747734287449/200000000000000000:ℚ) (5470664157933,5475404476073), powerIntervalFromScaled (28617327817744279/31250000000000000:ℚ) (8795216088301,8796837536298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (21011628912226,21083314885997), powerIntervalFromScaled (75400312139/51394944000:ℚ) (23060408034384,23148961624189)⟩,⟨powerIntervalFromScaled (157493811606447449/200000000000000000:ℚ) (7057228597156,7060761365182), powerIntervalFromScaled (32987102436369279/31250000000000000:ℚ) (10819870643667,10821096731111)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22210717550010,22292168954043), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241)⟩,⟨powerIntervalFromScaled (105565989941136771/125000000000000000:ℚ) (7815391068089,7818157728157), powerIntervalFromScaled (558562455709315701/500000000000000000:ℚ) (11750761177373,11753487593947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172565589/822319104:ℚ) (21673594704886,21750633746229), powerIntervalFromScaled (19085932897/12848736000:ℚ) (23694061483174,23788006085516)⟩,⟨powerIntervalFromScaled (98851954377086771/125000000000000000:ℚ) (7101020611271,7104512193473), powerIntervalFromScaled (533319045473065701/500000000000000000:ℚ) (10985258476050,10986742967534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (23060408034384,23148961624189), powerIntervalFromScaled (1963766233/1284873600:ℚ) (25212740458260,25319921040056)⟩,⟨powerIntervalFromScaled (116187120995811771/125000000000000000:ℚ) (8988409073475,8989785656974), powerIntervalFromScaled (609914793200065701/500000000000000000:ℚ) (13356884580176,13362445123386)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241), powerIntervalFromScaled (4621328501/3023232000:ℚ) (25221092550666,25328347119231)⟩,⟨powerIntervalFromScaled (1007756456042004321/1000000000000000000:ℚ) (10113181965569,10113345637873), powerIntervalFromScaled (1158009835455502759/1000000000000000000:ℚ) (12382393426417,12386198905471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19085932897/12848736000:ℚ) (23694061483174,23788006085516), powerIntervalFromScaled (311491690903/205579776000:ℚ) (24740931650313,24843953646473)⟩,⟨powerIntervalFromScaled (957701051790804321/1000000000000000000:ℚ) (9389011182224,9389861183725), powerIntervalFromScaled (1109570488179702759/1000000000000000000:ℚ) (11635192462406,11637726661902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (25212740458260,25319921040056), powerIntervalFromScaled (9426566813/6046464000:ℚ) (26327979508687,26445151054977)⟩,⟨powerIntervalFromScaled (1109568949299404321/1000000000000000000:ℚ) (11635168956881,11637703117450), powerIntervalFromScaled (1269690229030102759/1000000000000000000:ℚ) (14159514441949,14166597837533)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (25221092550666,25328347119231), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26270694292077,26387347235941)⟩,⟨powerIntervalFromScaled (1072714975959095661/1000000000000000000:ℚ) (11076540389145,11078169040007), powerIntervalFromScaled (1228820417077733969/1000000000000000000:ℚ) (13500526642768,13506354734095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311491690903/205579776000:ℚ) (24740931650313,24843953646473), powerIntervalFromScaled (158804227727/102789888000:ℚ) (25812343429438,25924867855161)⟩,⟨powerIntervalFromScaled (1024698885923795661/1000000000000000000:ℚ) (10361788913563,10362318471757), powerIntervalFromScaled (1182572478999733969/1000000000000000000:ℚ) (12766811799177,12771296885542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9426566813/6046464000:ℚ) (26327979508687,26445151054977), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27469392137511,27597015543048)⟩,⟨powerIntervalFromScaled (1183403671761195661/1000000000000000000:ℚ) (12779884721688,12784393215522), powerIntervalFromScaled (1349787247788433969/1000000000000000000:ℚ) (15479153338446,15488881427321)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26270694292077,26387347235941), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27343498736742,27469958400656)⟩,⟨powerIntervalFromScaled (1137431891424656299/1000000000000000000:ℚ) (12063188483978,12066442688707), powerIntervalFromScaled (129944721731893311/100000000000000000:ℚ) (14645467165338,14653504681492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158804227727/102789888000:ℚ) (25812343429438,25924867855161), powerIntervalFromScaled (64745044001/41115955200:ℚ) (26908382881087,27030841135480)⟩,⟨powerIntervalFromScaled (1091596805160756299/1000000000000000000:ℚ) (11361672889025,11363758780698), powerIntervalFromScaled (125553549080133311/100000000000000000:ℚ) (13930169086060,13936810481638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27469392137511,27597015543048), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28637070228669,28775613210308)⟩,⟨powerIntervalFromScaled (1257301675968056299/1000000000000000000:ℚ) (13958721946293,13965418074978), powerIntervalFromScaled (143001269828413311/100000000000000000:ℚ) (16837257444080,16849876653104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27343498736742,27469958400656), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28439582695272,28576263125668)⟩,⟨powerIntervalFromScaled (600945006602808537/500000000000000000:ℚ) (13071717038756,13076753046303), powerIntervalFromScaled (136987068672745211/100000000000000000:ℚ) (15815769837536,15826199065972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64745044001/41115955200:ℚ) (26908382881087,27030841135480), powerIntervalFromScaled (82460496139/51394944000:ℚ) (28029134717120,28161964480455)⟩,⟨powerIntervalFromScaled (579189213820058537/500000000000000000:ℚ) (12388134810473,12391950314475), powerIntervalFromScaled (132844082220615211/100000000000000000:ℚ) (15123867290221,15132866800053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28637070228669,28775613210308), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29831104224613,29981041233022)⟩,⟨powerIntervalFromScaled (665623581199158537/500000000000000000:ℚ) (15170427707353,15179522019074), powerIntervalFromScaled (151034849746285211/100000000000000000:ℚ) (18232556336177,18248310320976)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28439582695272,28576263125668), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28996378183489,29138326027211)⟩,⟨powerIntervalFromScaled (1289112581693861121/1000000000000000000:ℚ) (14476112999837,14483815328206), powerIntervalFromScaled (1383270711531097333/1000000000000000000:ℚ) (16041625022536,16052530486546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82460496139/51394944000:ℚ) (28029134717120,28161964480455), powerIntervalFromScaled (39164749039/24185856000:ℚ) (28598803894336,28736985483260)⟩,⟨powerIntervalFromScaled (1248067783878661121/1000000000000000000:ℚ) (13809645945826,13816057241235), powerIntervalFromScaled (1343136657135997333/1000000000000000000:ℚ) (15368184916637,15377684169746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29831104224613,29981041233022), powerIntervalFromScaled (342555631909/205579776000:ℚ) (30438032568162,30593846589810)⟩,⟨powerIntervalFromScaled (1428264734627961121/1000000000000000000:ℚ) (16807287275809,16819840932415), powerIntervalFromScaled (1528822767790997333/1000000000000000000:ℚ) (18558312567875,18574821030182)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28996378183489,29138326027211), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29559021840735,29706342716077)⟩,⟨powerIntervalFromScaled (1321752640301059881/1000000000000000000:ℚ) (15013083723233,15021858497655), powerIntervalFromScaled (708843263050687959/500000000000000000:ℚ) (16626273501774,16638432877243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39164749039/24185856000:ℚ) (28598803894336,28736985483260), powerIntervalFromScaled (335958749107/205579776000:ℚ) (29174682346753,29318327500812)⟩,⟨powerIntervalFromScaled (1281995211385759881/1000000000000000000:ℚ) (14359839991215,14367313841409), powerIntervalFromScaled (689442502287437959/500000000000000000:ℚ) (15967594180208,15978343035660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342555631909/205579776000:ℚ) (30438032568162,30593846589810), powerIntervalFromScaled (11523532303/6852659200:ℚ) (31051583175558,31213395309670)⟩,⟨powerIntervalFromScaled (1465918078768359881/1000000000000000000:ℚ) (17456568599108,17470559411520), powerIntervalFromScaled (784195892730337959/500000000000000000:ℚ) (19262081499587,19280247897224)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29559021840735,29706342716077), powerIntervalFromScaled (170474092199/102789888000:ℚ) (30127522954431,30280323173138)⟩,⟨powerIntervalFromScaled (1354321011275873317/1000000000000000000:ℚ) (15554944755356,15564829798365), powerIntervalFromScaled (1452039433877760869/1000000000000000000:ℚ) (17216352875993,17229807854871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (335958749107/205579776000:ℚ) (29174682346753,29318327500812), powerIntervalFromScaled (135606852553/82231910400:ℚ) (29756780304143,29906001526024)⟩,⟨powerIntervalFromScaled (1315887061877673317/1000000000000000000:ℚ) (14916136240336,14924715313349), powerIntervalFromScaled (1414607269166360869/1000000000000000000:ℚ) (16573696998209,16585742383318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (31051583175558,31213395309670), powerIntervalFromScaled (348856306271/205579776000:ℚ) (31671766968202,31839699132095)⟩,⟨powerIntervalFromScaled (1503577144758173317/1000000000000000000:ℚ) (18113611039713,18129091620569), powerIntervalFromScaled (1607977029773460869/1000000000000000000:ℚ) (19974299083919,19994181056458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (30127522954431,30280323173138), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30701890745388,30860277308563)⟩,⟨powerIntervalFromScaled (1386815836634074001/1000000000000000000:ℚ) (16101545220281,16112577803095), powerIntervalFromScaled (743163700082673523/500000000000000000:ℚ) (17811708236641,17826499945133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135606852553/82231910400:ℚ) (29756780304143,29906001526024), powerIntervalFromScaled (171037756829/102789888000:ℚ) (30345107920198,30500018471045)⟩,⟨powerIntervalFromScaled (1349741571605274001/1000000000000000000:ℚ) (15478390355378,15488116866929), powerIntervalFromScaled (725150758206773523/500000000000000000:ℚ) (17186346071897,17199734454566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348856306271/205579776000:ℚ) (31671766968202,31839699132095), powerIntervalFromScaled (88001660863/51394944000:ℚ) (32298594786184,32472769710241)⟩,⟨powerIntervalFromScaled (1541240238011174001/1000000000000000000:ℚ) (18778283080417,18795305682662), powerIntervalFromScaled (823788320166573523/500000000000000000:ℚ) (20694831435259,20716486264377)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30701890745388,30860277308563), powerIntervalFromScaled (57813506523/34263296000:ℚ) (31282134368866,31446214962918)⟩,⟨powerIntervalFromScaled (1419235304384084909/1000000000000000000:ℚ) (16652737704500,16664954547325), powerIntervalFromScaled (380137110280130251/250000000000000000:ℚ) (18412188056691,18428357054922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (171037756829/102789888000:ℚ) (30345107920198,30500018471045), powerIntervalFromScaled (690267791867/411159552000:ℚ) (30939675273772,31100389168573)⟩,⟨powerIntervalFromScaled (1383557021865084909/1000000000000000000:ℚ) (16046461679565,16057377392439), powerIntervalFromScaled (371491465421505251/250000000000000000:ℚ) (17805397674269,17820175061777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (32298594786184,32472769710241), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32932077389621,33112618612330)⟩,⟨powerIntervalFromScaled (1578905708463684909/1000000000000000000:ℚ) (19450456556950,19469073072738), powerIntervalFromScaled (421797201515430251/250000000000000000:ℚ) (21423547933119,21447032540875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (31282134368866,31446214962918), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31868262915598,32038145908255)⟩,⟨powerIntervalFromScaled (362894411618704767/250000000000000000:ℚ) (17208378074932,17221815347414), powerIntervalFromScaled (388675155361961213/250000000000000000:ℚ) (19017644017710,19035230299570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (690267791867/411159552000:ℚ) (30939675273772,31100389168573), powerIntervalFromScaled (348192278209/205579776000:ℚ) (31540492370092,31707124373136)⟩,⟨powerIntervalFromScaled (354332934241354767/250000000000000000:ℚ) (16620213025246,16632359248852), powerIntervalFromScaled (380399616983986213/250000000000000000:ℚ) (18430711450403,18446923388374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32932077389621,33112618612330), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33572225459945,33759257323025)⟩,⟨powerIntervalFromScaled (404142987137579767/250000000000000000:ℚ) (20130006469958,20150268429700), powerIntervalFromScaled (431702940731211213/250000000000000000:ℚ) (22160321043758,22185691991042)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31868262915598,32038145908255), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32460285412785,32636079849169)⟩,⟨powerIntervalFromScaled (741920568436486927/500000000000000000:ℚ) (17768325311405,17783018633232), powerIntervalFromScaled (1588782052246542107/1000000000000000000:ℚ) (19627930850383,19646973843525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348192278209/205579776000:ℚ) (31540492370092,31707124373136), powerIntervalFromScaled (702501320969/411159552000:ℚ) (32147569141947,32320234762341)⟩,⟨powerIntervalFromScaled (725532041161186927/500000000000000000:ℚ) (17199510479861,17212928069938), powerIntervalFromScaled (1557197543563742107/1000000000000000000:ℚ) (19062150234225,19079841805777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33572225459945,33759257323025), powerIntervalFromScaled (72291530999/41115955200:ℚ) (34219049601177,34412697244764)⟩,⟨powerIntervalFromScaled (827118695653836927/500000000000000000:ℚ) (20816810812134,20838769383682), powerIntervalFromScaled (1766443791806042107/1000000000000000000:ℚ) (22905026155874,22932339641006)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32460285412785,32636079849169), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32758509696672,32937300957461)⟩,⟨powerIntervalFromScaled (382404409939962467/250000000000000000:ℚ) (18572369049785,18588910254561), powerIntervalFromScaled (1592518342358206491/1000000000000000000:ℚ) (19695202235289,19714407489776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (702501320969/411159552000:ℚ) (32147569141947,32320234762341), powerIntervalFromScaled (1411119406489/822319104000:ℚ) (32453457990672,32629183967205)⟩,⟨powerIntervalFromScaled (374586503169012467/250000000000000000:ℚ) (18021888461834,18037158980411), powerIntervalFromScaled (1561706643332606491/1000000000000000000:ℚ) (19142604941872,19160487227408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (34219049601177,34412697244764), powerIntervalFromScaled (726065647171/411159552000:ℚ) (34544968491277,34741971200875)⟩,⟨powerIntervalFromScaled (426373514649762467/250000000000000000:ℚ) (21762956148237,21787305269961), powerIntervalFromScaled (1772985366699606491/1000000000000000000:ℚ) (23028685416688,23056324873377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32758509696672,32937300957461), powerIntervalFromScaled (3706045013/2141456000:ℚ) (33058210825084,33240026423825)⟩,⟨powerIntervalFromScaled (772923259074860057/500000000000000000:ℚ) (18860087833217,18877302588540), powerIntervalFromScaled (1609344417954328603/1000000000000000000:ℚ) (19999045618767,20018987865985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1411119406489/822319104000:ℚ) (32453457990672,32629183967205), powerIntervalFromScaled (8857726069/5139494400:ℚ) (32760915450836,32939730938096)⟩,⟨powerIntervalFromScaled (757670673774860057/500000000000000000:ℚ) (18320416690559,18336373347011), powerIntervalFromScaled (1579314869381428603/1000000000000000000:ℚ) (19457798990254,19476433104043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (726065647171/411159552000:ℚ) (34544968491277,34741971200875), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34872560341159,35072949699065)⟩,⟨powerIntervalFromScaled (862246198805110057/500000000000000000:ℚ) (22116978585019,22142237574520), powerIntervalFromScaled (1792636745478328603/1000000000000000000:ℚ) (23401419418677,23430047190791)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (33058210825084,33240026423825), powerIntervalFromScaled (357263534933/205579776000:ℚ) (33359389908985,33544257442819)⟩,⟨powerIntervalFromScaled (1562054961240889831/1000000000000000000:ℚ) (19148824307145,19166721355705), powerIntervalFromScaled (1626151553443401391/1000000000000000000:ℚ) (20303998594105,20324687216338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8857726069/5139494400:ℚ) (32760915450836,32939730938096), powerIntervalFromScaled (1423352935591/822319104000:ℚ) (33069942744172,33251876988619)⟩,⟨powerIntervalFromScaled (1532325423816089831/1000000000000000000:ℚ) (18620278418773,18636931336375), powerIntervalFromScaled (1596913508023401391/1000000000000000000:ℚ) (19774428877464,19793825654513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34872560341159,35072949699065), powerIntervalFromScaled (732366321533/411159552000:ℚ) (35201826455097,35405634142087)⟩,⟨powerIntervalFromScaled (1743489912848389831/1000000000000000000:ℚ) (22472770976302,22498952613757), powerIntervalFromScaled (1812289223370201391/1000000000000000000:ℚ) (23776044890393,23805674618421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (33359389908985,33544257442819), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33662048055549,33849995204972)⟩,⟨powerIntervalFromScaled (1578242766238375209/1000000000000000000:ℚ) (19438561837106,19457149852666), powerIntervalFromScaled (41073488257960487/25000000000000000:ℚ) (20610044110230,20631488419558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1423352935591/822319104000:ℚ) (33069942744172,33251876988619), powerIntervalFromScaled (714734850071/411159552000:ℚ) (33380541088097,33565623427794)⟩,⟨powerIntervalFromScaled (1549298049757075209/1000000000000000000:ℚ) (18921457957793,18938817202701), powerIntervalFromScaled (40362558815015487/25000000000000000:ℚ) (20092478590813,20112648808481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732366321533/411159552000:ℚ) (35201826455097,35405634142087), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35532768132754,35740025927798)⟩,⟨powerIntervalFromScaled (1762486420849575209/1000000000000000000:ℚ) (22830319031915,22857436051672), powerIntervalFromScaled (45798565065025487/25000000000000000:ℚ) (24152547296123,24183192575072)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33662048055549,33849995204972), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33966186368187,34157240896818)⟩,⟨powerIntervalFromScaled (24912652072044081/15625000000000000:ℚ) (19729283950049,19748571537511), powerIntervalFromScaled (165970813250958169/100000000000000000:ℚ) (20917165275776,20939374514109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (714734850071/411159552000:ℚ) (33380541088097,33565623427794), powerIntervalFromScaled (84446262629/48371712000:ℚ) (33692711695747,33880971560093)⟩,⟨powerIntervalFromScaled (24472797435400331/15625000000000000:ℚ) (19223939785484,19242015366742), powerIntervalFromScaled (163208119883708169/100000000000000000:ℚ) (20411932281947,20432886659919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35532768132754,35740025927798), powerIntervalFromScaled (49244466393/27410636800:ℚ) (35865386669215,36076126449188)⟩,⟨powerIntervalFromScaled (55671304385353787/31250000000000000:ℚ) (23189608614572,23217673705117), powerIntervalFromScaled (185159668774658169/100000000000000000:ℚ) (24530912251079,24562586630412)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33966186368187,34157240896818), powerIntervalFromScaled (90428293997/51394944000:ℚ) (34271805946574,34465995700922)⟩,⟨powerIntervalFromScaled (805277831022017077/500000000000000000:ℚ) (20020974330680,20040970026146), powerIntervalFromScaled (419114286583416017/250000000000000000:ℚ) (21225345355500,21248328694613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84446262629/48371712000:ℚ) (33692711695747,33880971560093), powerIntervalFromScaled (360425807311/205579776000:ℚ) (34006455776007,34197922685475)⟩,⟨powerIntervalFromScaled (791604097400017077/500000000000000000:ℚ) (19527708542124,19546510411677), powerIntervalFromScaled (412412461197241017/250000000000000000:ℚ) (20732774262809,20754523463084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49244466393/27410636800:ℚ) (35865386669215,36076126449188), powerIntervalFromScaled (185454333269/102789888000:ℚ) (36199683355027,36413937094427)⟩,⟨powerIntervalFromScaled (900237846073417077/500000000000000000:ℚ) (23550625736109,23579651540044), powerIntervalFromScaled (467812821421041017/250000000000000000:ℚ) (24911125517743,24943842501327)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (34271805946574,34465995700922), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34578907886680,34776260795914)⟩,⟨powerIntervalFromScaled (203335044799553971/125000000000000000:ℚ) (20313616817933,20334329088779), powerIntervalFromScaled (1693186360446335531/1000000000000000000:ℚ) (21534567766855,21558334308427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360425807311/205579776000:ℚ) (34006455776007,34197922685475), powerIntervalFromScaled (289563998759/164463820800:ℚ) (34321774533545,34516478099419)⟩,⟨powerIntervalFromScaled (200018167667466471/125000000000000000:ℚ) (19832749026415,19852287079126), powerIntervalFromScaled (1667208090796835531/1000000000000000000:ℚ) (21054989001760,21077543628636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (36199683355027,36413937094427), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36535659476228,36753459246894)⟩,⟨powerIntervalFromScaled (227433512405216471/125000000000000000:ℚ) (23913356553885,23943355667906), powerIntervalFromScaled (1890906205544335531/1000000000000000000:ℚ) (25293173002330,25326946048386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34578907886680,34776260795914), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34887493280796,35088037356513)⟩,⟨powerIntervalFromScaled (410695906913976909/250000000000000000:ℚ) (20607195401587,20628632646530), powerIntervalFromScaled (1709895565794826737/1000000000000000000:ℚ) (21844816076658,21869374852311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289563998759/164463820800:ℚ) (34321774533545,34516478099419), powerIntervalFromScaled (726968379173/411159552000:ℚ) (34638669168847,34836639092960)⟩,⟨powerIntervalFromScaled (404267573085601909/250000000000000000:ℚ) (20139046191660,20159330265328), powerIntervalFromScaled (1684755739439526737/1000000000000000000:ℚ) (21378561119851,21401931719914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36535659476228,36753459246894), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36873316314389,37094694285220)⟩,⟨powerIntervalFromScaled (459614696652676909/250000000000000000:ℚ) (24277787367286,24308772342166), powerIntervalFromScaled (1910561258665526737/1000000000000000000:ℚ) (25677040751395,25711883272448)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34887493280796,35088037356513), powerIntervalFromScaled (366162817043/205579776000:ℚ) (35197563217560,35401326553561)⟩,⟨powerIntervalFromScaled (829432638948718249/500000000000000000:ℚ) (20901694218976,20923864768150), powerIntervalFromScaled (1726584555573290491/1000000000000000000:ℚ) (22156073997901,22181433969248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (726968379173/411159552000:ℚ) (34638669168847,34836639092960), powerIntervalFromScaled (1460053522897/822319104000:ℚ) (34957140878248,35158406952724)⟩,⟨powerIntervalFromScaled (816991433351268249/500000000000000000:ℚ) (20446585142069,20467625017448), powerIntervalFromScaled (1702292595489590491/1000000000000000000:ℚ) (21703475387231,21727672449348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36873316314389,37094694285220), powerIntervalFromScaled (751268344619/411159552000:ℚ) (37212655146641,37437643583320)⟩,⟨powerIntervalFromScaled (928723790628368249/500000000000000000:ℚ) (24643904614379,24675887954949), powerIntervalFromScaled (1930216258549190491/1000000000000000000:ℚ) (26062714948555,26098640311390)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (35197563217560,35401326553561), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35509118781986,35716129554048)⟩,⟨powerIntervalFromScaled (104682819952648183/62500000000000000:ℚ) (21197097551831,21220009666862), powerIntervalFromScaled (43581328129434373/25000000000000000:ℚ) (22468325386638,22494495445329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1460053522897/822319104000:ℚ) (34957140878248,35158406952724), powerIntervalFromScaled (183271285931/102789888000:ℚ) (35277190853959,35481782960956)⟩,⟨powerIntervalFromScaled (103180180331948183/62500000000000000:ℚ) (20755351129211,20777156530037), powerIntervalFromScaled (42995461646704373/25000000000000000:ℚ) (22029716719654,22054750674969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (37212655146641,37437643583320), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37553677245715,37782308510432)⟩,⟨powerIntervalFromScaled (117277144509404433/62500000000000000:ℚ) (25011694868661,25044689033797), powerIntervalFromScaled (48746775520394373/25000000000000000:ℚ) (26450181911306,26487203436923)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35509118781986,35716129554048), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35822161055491,36032447521141)⟩,⟨powerIntervalFromScaled (211370370477282947/125000000000000000:ℚ) (21493389823217,21517051697298), powerIntervalFromScaled (879950536081289859/500000000000000000:ℚ) (22781554239010,22808543206784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183271285931/102789888000:ℚ) (35277190853959,35481782960956), powerIntervalFromScaled (1472287051999/822319104000:ℚ) (35598820284107,35806768395562)⟩,⟨powerIntervalFromScaled (208471271376945447/125000000000000000:ℚ) (21065329548563,21087910141577), powerIntervalFromScaled (868666579802339859/500000000000000000:ℚ) (22357270175169,22383151397100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37553677245715,37782308510432), powerIntervalFromScaled (252523006327/137053184000:ℚ) (37896383879973,38128690431152)⟩,⟨powerIntervalFromScaled (236927351273895447/125000000000000000:ℚ) (25381144835935,25415162238545), powerIntervalFromScaled (984762681581839859/500000000000000000:ℚ) (26839428087985,26877559051562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35822161055491,36032447521141), powerIntervalFromScaled (185306229049/102789888000:ℚ) (36136691115919,36350281614213)⟩,⟨powerIntervalFromScaled (853489312860597933/500000000000000000:ℚ) (21790555594592,21814975352570), powerIntervalFromScaled (1776528196201710239/1000000000000000000:ℚ) (23095744688351,23123561317084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1472287051999/822319104000:ℚ) (35598820284107,35806768395562), powerIntervalFromScaled (29568076331/16446382080:ℚ) (35922030352758,36133364530133)⟩,⟨powerIntervalFromScaled (842322274291397933/500000000000000000:ℚ) (21376505936241,21399871331219), powerIntervalFromScaled (1754836487793710239/1000000000000000000:ℚ) (22686120950862,22712859755104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (37896383879973,38128690431152), powerIntervalFromScaled (380359678081/205579776000:ℚ) (38240776313440,38476790705464)⟩,⟨powerIntervalFromScaled (957200454084697933/500000000000000000:ℚ) (25752241351296,25787294358310), powerIntervalFromScaled (1989179105326810239/1000000000000000000:ℚ) (27230440054792,27269693685643)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (36136691115919,36350281614213), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36452710037569,36669632988868)⟩,⟨powerIntervalFromScaled (10768574506107063/6250000000000000:ℚ) (22088579562939,22113765261393), powerIntervalFromScaled (448283574761103127/250000000000000000:ℚ) (23410881002384,23439533974151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29568076331/16446382080:ℚ) (35922030352758,36133364530133), powerIntervalFromScaled (1484520581101/822319104000:ℚ) (36246822239953,36461572633984)⟩,⟨powerIntervalFromScaled (5317205764565719/3125000000000000:ℚ) (21688865965775,21713025715558), powerIntervalFromScaled (443082065889003127/250000000000000000:ℚ) (23016254379759,23043861024289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (38240776313440,38476790705464), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38586855805840,38826610688783)⟩,⟨powerIntervalFromScaled (1510453469319711/781250000000000:ℚ) (26124971376199,26161072308562), powerIntervalFromScaled (502208017258978127/250000000000000000:ℚ) (27623204512951,27663593994496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36452710037569,36669632988868), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36770218891219,36990502796973)⟩,⟨powerIntervalFromScaled (43473566687653559/25000000000000000:ℚ) (22387446558019,22413406185346), powerIntervalFromScaled (904859592239267961/500000000000000000:ℚ) (23726947580542,23756445507672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1484520581101/822319104000:ℚ) (36246822239953,36461572633984), powerIntervalFromScaled (372659336413/205579776000:ℚ) (36573197121735,36791393972181)⟩,⟨powerIntervalFromScaled (42958847193613559/25000000000000000:ℚ) (22002395445059,22027359045585), powerIntervalFromScaled (894904150999667961/500000000000000000:ℚ) (23347655927819,23376140612896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38586855805840,38826610688783), powerIntervalFromScaled (63918335877/34263296000:ℚ) (38934623612623,39178151731983)⟩,⟨powerIntervalFromScaled (48808931108331059/25000000000000000:ℚ) (26499321995656,26536483128319), powerIntervalFromScaled (1014242038989767961/500000000000000000:ℚ) (28017708285952,28059246755680)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36770218891219,36990502796973), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36929532376207,37151507472510)⟩,⟨powerIntervalFromScaled (352562720423647543/200000000000000000:ℚ) (22836492647827,22863625889663), powerIntervalFromScaled (905072093436917129/500000000000000000:ℚ) (23735064512597,23764584219395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372659336413/205579776000:ℚ) (36573197121735,36791393972181), powerIntervalFromScaled (597478291171/328927641600:ℚ) (36736978552024,36956909998339)⟩,⟨powerIntervalFromScaled (348622285033967543/200000000000000000:ℚ) (22465665160024,22491828290626), powerIntervalFromScaled (895342219728367129/500000000000000000:ℚ) (23364305539654,23392834517220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (38934623612623,39178151731983), powerIntervalFromScaled (1537190398229/822319104000:ℚ) (39109141025078,39354568071954)⟩,⟨powerIntervalFromScaled (395850814851727543/200000000000000000:ℚ) (27032759589875,27071444624400), powerIntervalFromScaled (1015225123409117129/500000000000000000:ℚ) (28057274497027,28098928646835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36929532376207,37151507472510), powerIntervalFromScaled (375062099153/205579776000:ℚ) (37089218744156,37312892186679)⟩,⟨powerIntervalFromScaled (177082203358505571/100000000000000000:ℚ) (22987767554567,23015299043635), powerIntervalFromScaled (1818379816110150069/1000000000000000000:ℚ) (23892524828492,23922467829185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (597478291171/328927641600:ℚ) (36736978552024,36956909998339), powerIntervalFromScaled (1496754110203/822319104000:ℚ) (36901156170181,37122829805576)⟩,⟨powerIntervalFromScaled (175156665116675571/100000000000000000:ℚ) (22624573318427,22651151091979), powerIntervalFromScaled (1799373577999850069/1000000000000000000:ℚ) (23529630168113,23558599880397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1537190398229/822319104000:ℚ) (39109141025078,39354568071954), powerIntervalFromScaled (154034073541/82231910400:ℚ) (39284080985005,39531415181433)⟩,⟨powerIntervalFromScaled (198878289847215571/100000000000000000:ℚ) (27222540009641,27261770877472), powerIntervalFromScaled (2040232115585550069/1000000000000000000:ℚ) (28254379902172,28296611527479)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (37089218744156,37312892186679), powerIntervalFromScaled (250535803997/137053184000:ℚ) (37249278127934,37474657082421)⟩,⟨powerIntervalFromScaled (889412375747901263/500000000000000000:ℚ) (23139246913255,23167178625982), powerIntervalFromScaled (228326250778332277/125000000000000000:ℚ) (24050206807878,24080575197761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1496754110203/822319104000:ℚ) (36901156170181,37122829805576), powerIntervalFromScaled (2999624984957/1644638208000:ℚ) (37065730122099,37289153550844)⟩,⟨powerIntervalFromScaled (880009247049151263/500000000000000000:ℚ) (22783768340445,22810763118991), powerIntervalFromScaled (226007456633619777/125000000000000000:ℚ) (23695261262613,23724674206114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (39284080985005,39531415181433), powerIntervalFromScaled (514497024197/274106368000:ℚ) (39459443648147,39708693228018)⟩,⟨powerIntervalFromScaled (999155487790351263/500000000000000000:ℚ) (27412721158416,27452500926147), powerIntervalFromScaled (256251702598294777/125000000000000000:ℚ) (28451909947098,28494722281488)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (37249278127934,37474657082421), powerIntervalFromScaled (188272656419/102789888000:ℚ) (37409710660194,37636802302451)⟩,⟨powerIntervalFromScaled (1786821733697590071/1000000000000000000:ℚ) (23290928871109,23319262775404), powerIntervalFromScaled (1834834733515161651/1000000000000000000:ℚ) (24208108552606,24238904418310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2999624984957/1644638208000:ℚ) (37065730122099,37289153550844), powerIntervalFromScaled (751435437377/411159552000:ℚ) (37230700553430,37455881390838)⟩,⟨powerIntervalFromScaled (1768466933114090071/1000000000000000000:ℚ) (22943248496595,22970662635057), powerIntervalFromScaled (1816742642353861651/1000000000000000000:ℚ) (23861197057916,23891055721947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (514497024197/274106368000:ℚ) (39459443648147,39708693228018), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39635229169990,39886402379030)⟩,⟨powerIntervalFromScaled (2007838285718890071/1000000000000000000:ℚ) (27603301462831,27643633191287), powerIntervalFromScaled (2059794741173061651/1000000000000000000:ℚ) (28649863032055,28693259303379)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (37409710660194,37636802302451), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37570516473377,37799327989256)⟩,⟨powerIntervalFromScaled (1794812958148646597/1000000000000000000:ℚ) (23442811583047,23471549638303), powerIntervalFromScaled (1843053974385962883/1000000000000000000:ℚ) (24366228172186,24397453591681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751435437377/411159552000:ℚ) (37230700553430,37455881390838), powerIntervalFromScaled (3011858514059/1644638208000:ℚ) (37396067609580,37623013481991)⟩,⟨powerIntervalFromScaled (1776911947472246597/1000000000000000000:ℚ) (23103012065129,23130847911304), powerIntervalFromScaled (1825422523659462883/1000000000000000000:ℚ) (24027435796454,24057742663142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39635229169990,39886402379030), powerIntervalFromScaled (91164220409/48371712000:ℚ) (39811437705757,40064542801512)⟩,⟨powerIntervalFromScaled (2017364809128246597/1000000000000000000:ℚ) (27794279356633,27835166100871), powerIntervalFromScaled (2069575455611562883/1000000000000000000:ℚ) (28848237564345,28892220994718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37570516473377,37799327989256), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37731695699706,37962234285096)⟩,⟨powerIntervalFromScaled (901399201458518967/500000000000000000:ℚ) (23594893211606,23624037368705), powerIntervalFromScaled (925633852683079837/500000000000000000:ℚ) (24524563783697,24556220826300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3011858514059/1644638208000:ℚ) (37396067609580,37623013481991), powerIntervalFromScaled (301797527861/164463820800:ℚ) (37561831435713,37790549980480)⟩,⟨powerIntervalFromScaled (892676758268668967/500000000000000000:ℚ) (23263057331928,23291317226494), powerIntervalFromScaled (917049637452279837/500000000000000000:ℚ) (24193975728240,24224733272530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91164220409/48371712000:ℚ) (39811437705757,40064542801512), powerIntervalFromScaled (258823680689/137053184000:ℚ) (39988069410411,40243114662233)⟩,⟨powerIntervalFromScaled (1013445263077518967/500000000000000000:ℚ) (27985653280587,28027098089895), powerIntervalFromScaled (1039677871539929837/500000000000000000:ℚ) (29047031958241,29091605764039)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37731695699706,37962234285096), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37893248471195,38125521332002)⟩,⟨powerIntervalFromScaled (1810778046179729183/1000000000000000000:ℚ) (23747171926870,23776724128191), powerIntervalFromScaled (929737951549215059/500000000000000000:ℚ) (24683113511718,24715204238092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (301797527861/164463820800:ℚ) (37561831435713,37790549980480), powerIntervalFromScaled (3024092043161/1644638208000:ℚ) (37727992176754,37958491042227)⟩,⟨powerIntervalFromScaled (1793791619780429183/1000000000000000000:ℚ) (23423382590442,23452068866961), powerIntervalFromScaled (921386437060465059/500000000000000000:ℚ) (24360815110793,24392025800447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (39988069410411,40243114662233), powerIntervalFromScaled (311218484263/164463820800:ℚ) (40165124438661,40422118127687)⟩,⟨powerIntervalFromScaled (2036415417250229183/1000000000000000000:ℚ) (28177421682422,28219427600319), powerIntervalFromScaled (1044567791333465059/500000000000000000:ℚ) (29246244634910,29291412026772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37893248471195,38125521332002), powerIntervalFromScaled (23719483763/12848736000:ℚ) (38055174919644,38289189271784)⟩,⟨powerIntervalFromScaled (1818751866221793181/1000000000000000000:ℚ) (23899645906405,23929608085828), powerIntervalFromScaled (1867678544340930489/1000000000000000000:ℚ) (24841875488270,24874401950432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3024092043161/1644638208000:ℚ) (37727992176754,37958491042227), powerIntervalFromScaled (94694025241/51394944000:ℚ) (37894549977384,38126836822896)⟩,⟨powerIntervalFromScaled (1802226236777693181/1000000000000000000:ℚ) (23583986141607,23613101126526), powerIntervalFromScaled (1851443299452130489/1000000000000000000:ℚ) (24527952209059,24559618504658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (40165124438661,40422118127687), powerIntervalFromScaled (48726336203/25697472000:ℚ) (40342602944954,40601553364095)⟩,⟨powerIntervalFromScaled (2045939462968393181/1000000000000000000:ℚ) (28369583016756,28412153080993), powerIntervalFromScaled (2098914953572030489/1000000000000000000:ℚ) (29445874022354,29491638205177)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (38055174919644,38289189271784), powerIntervalFromScaled (253502231367/137053184000:ℚ) (38217475176641,38453238246023)⟩,⟨powerIntervalFromScaled (91335992071744779/50000000000000000:ℚ) (24052313335173,24082687418087), powerIntervalFromScaled (468968901491257311/250000000000000000:ℚ) (25000847852726,25033812094051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94694025241/51394944000:ℚ) (37894549977384,38126836822896), powerIntervalFromScaled (3036325572263/1644638208000:ℚ) (38061504982046,38295587477898)⟩,⟨powerIntervalFromScaled (90532867360444779/50000000000000000:ℚ) (23744866293751,23774412306405), powerIntervalFromScaled (465027632288132311/250000000000000000:ℚ) (24695385295332,24727509650276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (40342602944954,40601553364095), powerIntervalFromScaled (520797698559/274106368000:ℚ) (40520505083485,40781420537405)⟩,⟨powerIntervalFromScaled (102773132198294779/50000000000000000:ℚ) (28562135745002,28605272987562), powerIntervalFromScaled (527173458775807311/250000000000000000:ℚ) (29645918555320,29692282728261)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (38217475176641,38453238246023), powerIntervalFromScaled (380994953893/205579776000:ℚ) (38380149373564,38617668396078)⟩,⟨powerIntervalFromScaled (1834681950316818233/1000000000000000000:ℚ) (24205172405476,24235960308784), powerIntervalFromScaled (47101676623880441/25000000000000000:ℚ) (25160028751760,25193432806984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3036325572263/1644638208000:ℚ) (38061504982046,38295587477898), powerIntervalFromScaled (1521221168407/822319104000:ℚ) (38228857334943,38464743162387)⟩,⟨powerIntervalFromScaled (1819084930857318233/1000000000000000000:ℚ) (23906021362538,23936000715153), powerIntervalFromScaled (46719363539652941/25000000000000000:ℚ) (24863112649176,24895697509686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (40520505083485,40781420537405), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40698831008190,40961719813294)⟩,⟨powerIntervalFromScaled (2064984941001218233/1000000000000000000:ℚ) (28755078335328,28798785782425), powerIntervalFromScaled (52961805166920441/25000000000000000:ℚ) (29846376675248,29893344031720)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (38380149373564,38617668396078), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38543197641582,38782479863086)⟩,⟨powerIntervalFromScaled (115164885716908219/62500000000000000:ℚ) (24358221316885,24389424949008), powerIntervalFromScaled (75690115936314771/40000000000000000:ℚ) (25319416339271,25353262234498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1521221168407/822319104000:ℚ) (38228857334943,38464743162387), powerIntervalFromScaled (609711820273/328927641600:ℚ) (38396607180042,38634304031266)⟩,⟨powerIntervalFromScaled (114219310475526969/62500000000000000:ℚ) (24067449670883,24097864668578), powerIntervalFromScaled (75097412609034771/40000000000000000:ℚ) (25031132557359,25064180362478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40698831008190,40961719813294), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40877580872755,41142451357168)⟩,⟨powerIntervalFromScaled (129656645933320719/62500000000000000:ℚ) (28948409262566,28992689934647), powerIntervalFromScaled (85130001912642771/40000000000000000:ℚ) (30047246830191,30094820557864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38543197641582,38782479863086), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38706620111654,38947672787959)⟩,⟨powerIntervalFromScaled (1850588483602828271/1000000000000000000:ℚ) (24511458276167,24543079537054), powerIntervalFromScaled (950216541764906199/500000000000000000:ℚ) (25479008776315,25513298529019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (609711820273/328927641600:ℚ) (38396607180042,38634304031266), powerIntervalFromScaled (763668966479/411159552000:ℚ) (38564754661070,38804270239188)⟩,⟨powerIntervalFromScaled (1835929437448828271/1000000000000000000:ℚ) (24229149548875,24260002489667), powerIntervalFromScaled (943046414326356199/500000000000000000:ℚ) (25199443313774,25232956495370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40877580872755,41142451357168), powerIntervalFromScaled (26197401787/13705318400:ℚ) (41056754830608,41323615334166)⟩,⟨powerIntervalFromScaled (2084026806720128271/1000000000000000000:ℚ) (29142127008153,29186983919896), powerIntervalFromScaled (1069013669075256199/500000000000000000:ℚ) (30248527474754,30296710755553)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38706620111654,38947672787959), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38870416914529,39113247311390)⟩,⟨powerIntervalFromScaled (464633216380999597/250000000000000000:ℚ) (24664881497227,24696922278359), powerIntervalFromScaled (954303798819070263/500000000000000000:ℚ) (25638804231049,25673539850081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763668966479/411159552000:ℚ) (38564754661070,38804270239188), powerIntervalFromScaled (3060792630467/1644638208000:ℚ) (38733299921521,38974641940552)⟩,⟨powerIntervalFromScaled (461086580116399597/250000000000000000:ℚ) (24391119333709,24422412508514), powerIntervalFromScaled (947373530277170263/500000000000000000:ℚ) (25368043219370,25402024202137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (41056754830608,41323615334166), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41236353034927,41505211909156)⟩,⟨powerIntervalFromScaled (523386584354849597/250000000000000000:ℚ) (29336230060058,29381666220376), powerIntervalFromScaled (1073902028707370263/500000000000000000:ℚ) (30450217070025,30499013080127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38870416914529,39113247311390), powerIntervalFromScaled (383961381263/205579776000:ℚ) (39034588180751,39279203573850)⟩,⟨powerIntervalFromScaled (37329425922922743/20000000000000000:ℚ) (24818489201032,24850951385426), powerIntervalFromScaled (958388209079166839/500000000000000000:ℚ) (25798800878652,25833984364242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3060792630467/1644638208000:ℚ) (38733299921521,38974641940552), powerIntervalFromScaled (1533454697509/822319104000:ℚ) (38902243104650,39145419289507)⟩,⟨powerIntervalFromScaled (37055191936906743/20000000000000000:ℚ) (24553357369616,24585093062251), powerIntervalFromScaled (951698994862016839/500000000000000000:ℚ) (25536930582072,25571381783527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41236353034927,41505211909156), powerIntervalFromScaled (789072390791/411159552000:ℚ) (41416375638640,41687241246740)⟩,⟨powerIntervalFromScaled (42061298163718743/20000000000000000:ℚ) (29530716912717,29576735324755), powerIntervalFromScaled (1078790092723666839/500000000000000000:ℚ) (30652314083503,30701725993341)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (39034588180751,39279203573850), powerIntervalFromScaled (256468658737/137053184000:ℚ) (39199134040655,39445541715589)⟩,⟨powerIntervalFromScaled (1874403754482968679/1000000000000000000:ℚ) (24972279615555,25005165077775), powerIntervalFromScaled (481234880656005017/250000000000000000:ℚ) (25958996901274,25994630245039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1533454697509/822319104000:ℚ) (38902243104650,39145419289507), powerIntervalFromScaled (3073026159569/1644638208000:ℚ) (39071584353481,39316602439953)⟩,⟨powerIntervalFromScaled (1861169246872868679/1000000000000000000:ℚ) (24715862007781,24748042494969), powerIntervalFromScaled (478011398765105017/250000000000000000:ℚ) (25706103716725,25741027547217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (41416375638640,41687241246740), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41596822794421,41869703511252)⟩,⟨powerIntervalFromScaled (2112582500271868679/1000000000000000000:ℚ) (29725586066973,29772189728111), powerIntervalFromScaled (541838925547580017/250000000000000000:ℚ) (30854816989045,30904847963301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (39199134040655,39445541715589), powerIntervalFromScaled (96361148737/51394944000:ℚ) (39364054624371,39612261876639)⟩,⟨powerIntervalFromScaled (1882330219648656541/1000000000000000000:ℚ) (25126250975712,25159561581870), powerIntervalFromScaled (241637111084419879/125000000000000000:ℚ) (26119390487961,26155475672907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3073026159569/1644638208000:ℚ) (39071584353481,39316602439953), powerIntervalFromScaled (4528151359/2418585600:ℚ) (39241323810802,39488191545543)⟩,⟨powerIntervalFromScaled (1869575250931256541/1000000000000000000:ℚ) (24878631606289,24911259157663), powerIntervalFromScaled (240086231945719879/125000000000000000:ℚ) (25875560945010,25910959807716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41596822794421,41869703511252), powerIntervalFromScaled (198055681993/102789888000:ℚ) (41777694654697,42052598866762)⟩,⟨powerIntervalFromScaled (2122099095025256541/1000000000000000000:ℚ) (29920836030004,29968027931854), powerIntervalFromScaled (272141323460957379/125000000000000000:ℚ) (31057724266787,31108377464395)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (39364054624371,39612261876639), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39529350061823,39779364196815)⟩,⟨powerIntervalFromScaled (1890250670856963287/1000000000000000000:ℚ) (25280401523293,25314139131059), powerIntervalFromScaled (1941248494059253797/1000000000000000000:ℚ) (26279979834616,26316518835145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4528151359/2418585600:ℚ) (39241323810802,39488191545543), powerIntervalFromScaled (3085259688671/1644638208000:ℚ) (39411461619168,39660186759680)⟩,⟨powerIntervalFromScaled (1877977589500063287/1000000000000000000:ℚ) (25041664530047,25074741408148), powerIntervalFromScaled (1929330750345753797/1000000000000000000:ℚ) (26045300595395,26081176886324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (41777694654697,42052598866762), powerIntervalFromScaled (12700766345/6578552832:ℚ) (41958991371644,42235927477075)⟩,⟨powerIntervalFromScaled (2131614673889563287/1000000000000000000:ℚ) (30116465315265,30164248443676), powerIntervalFromScaled (2186904822085253797/1000000000000000000:ℚ) (31261034403103,31312312977247)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39529350061823,39779364196815), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39695020482730,39946848815710)⟩,⟨powerIntervalFromScaled (1898165087420022763/1000000000000000000:ℚ) (25434729506901,25468895965509), powerIntervalFromScaled (243674289578366801/125000000000000000:ℚ) (26440763143908,26477757925822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3085259688671/1644638208000:ℚ) (39411461619168,39660186759680), powerIntervalFromScaled (1545688226611/822319104000:ℚ) (39581997920904,39832588235523)⟩,⟨powerIntervalFromScaled (1886376243154522763/1000000000000000000:ℚ) (25204959150708,25238487610994), powerIntervalFromScaled (242246032326029301/125000000000000000:ℚ) (26215321003055,26251677111049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (41958991371644,42235927477075), powerIntervalFromScaled (265124355051/137053184000:ℚ) (42140713097191,42419689505732)⟩,⟨powerIntervalFromScaled (2141129218402122763/1000000000000000000:ℚ) (30312472442413,30360849777468), powerIntervalFromScaled (274584798203641801/125000000000000000:ℚ) (31464745890523,31516652988637)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39695020482730,39946848815710), powerIntervalFromScaled (775338830951/411159552000:ℚ) (39861066016607,40114715872705)⟩,⟨powerIntervalFromScaled (1906073448748327341/1000000000000000000:ℚ) (25589233181903,25623830332154), powerIntervalFromScaled (244691791791756947/125000000000000000:ℚ) (26601738625232,26639191145738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1545688226611/822319104000:ℚ) (39581997920904,39832588235523), powerIntervalFromScaled (3097493217773/1644638208000:ℚ) (39752932858101,40005396125983)⟩,⟨powerIntervalFromScaled (1894771192565727341/1000000000000000000:ℚ) (25368513846631,25402496137477), powerIntervalFromScaled (243325294957731947/125000000000000000:ℚ) (26385620509800,26422458816537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (42140713097191,42419689505732), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42322859983022,42603885116012)⟩,⟨powerIntervalFromScaled (2150642710194427341/1000000000000000000:ℚ) (30508855937268,30557830453287), powerIntervalFromScaled (275806407333094447/125000000000000000:ℚ) (31668857227678,31721395991443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (39861066016607,40114715872705), powerIntervalFromScaled (194205511159/102789888000:ℚ) (40027486792765,40282965506961)⟩,⟨powerIntervalFromScaled (1913975734348798077/1000000000000000000:ℚ) (25743910810349,25778940484623), powerIntervalFromScaled (98283426261983557/50000000000000000:ℚ) (26762904494649,26800816702364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3097493217773/1644638208000:ℚ) (39752932858101,40005396125983), powerIntervalFromScaled (775902495581/411159552000:ℚ) (39924266572622,40178610583728)⟩,⟨powerIntervalFromScaled (1903162418498198077/1000000000000000000:ℚ) (25532327002782,25566765365483), powerIntervalFromScaled (97761651645818557/50000000000000000:ℚ) (26556197464036,26593520344029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42322859983022,42603885116012), powerIntervalFromScaled (399261701167/205579776000:ℚ) (42505432180571,42788514470932)⟩,⟨powerIntervalFromScaled (2160155130990298077/1000000000000000000:ℚ) (30705614331732,30755188997271), powerIntervalFromScaled (110811171081838557/50000000000000000:ℚ) (31873366919251,31926540484597)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (40027486792765,40282965506961), powerIntervalFromScaled (259435086107/137053184000:ℚ) (40194282940314,40451597857425)⟩,⟨powerIntervalFromScaled (960935961912561509/500000000000000000:ℚ) (25898760660940,25934224683197), powerIntervalFromScaled (986898433752458497/500000000000000000:ℚ) (26924258974819,26962632809775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775902495581/411159552000:ℚ) (39924266572622,40178610583728), powerIntervalFromScaled (24877813975/13157105664:ℚ) (40095999206100,40352231761180)⟩,⟨powerIntervalFromScaled (955774950905411509/500000000000000000:ℚ) (25696397010706,25731293679480), powerIntervalFromScaled (981930128940208497/500000000000000000:ℚ) (26727050220672,26764860041274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (42505432180571,42788514470932), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42688429841029,42973577733248)⟩,⟨powerIntervalFromScaled (1084833231302861509/500000000000000000:ℚ) (30902746163742,30952923941594), powerIntervalFromScaled (1112997427543608497/500000000000000000:ℚ) (32078273475901,32132084973005)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (40194282940314,40451597857425), powerIntervalFromScaled (22934955059/12092928000:ℚ) (40361454588160,40620613062829)⟩,⟨powerIntervalFromScaled (1929761996875689053/1000000000000000000:ℚ) (26053781008942,26089681194732), powerIntervalFromScaled (1981919339392460011/1000000000000000000:ℚ) (27085800294949,27124637688599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24877813975/13157105664:ℚ) (40095999206100,40352231761180), powerIntervalFromScaled (1557921755713/822319104000:ℚ) (40268130899938,40526259810519)⟩,⟨powerIntervalFromScaled (1919933623454289053/1000000000000000000:ℚ) (25860722268425,25896079470420), powerIntervalFromScaled (1972484014161460011/1000000000000000000:ℚ) (26898177141075,26936476262480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42688429841029,42973577733248), powerIntervalFromScaled (9431455759/4837171200:ℚ) (42871853115344,43159075065456)⟩,⟨powerIntervalFromScaled (2179176686947189053/1000000000000000000:ℚ) (31100249977194,31151033824392), powerIntervalFromScaled (2235765539655160011/1000000000000000000:ℚ) (32283575414213,32338027967497)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (40361454588160,40620613062829), powerIntervalFromScaled (781271685691/411159552000:ℚ) (40529001865010,40790011261692)⟩,⟨powerIntervalFromScaled (1937645933293958527/1000000000000000000:ℚ) (26208970136153,26245308292620), powerIntervalFromScaled (99501795963295433/50000000000000000:ℚ) (27247526690743,27286829565964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557921755713/822319104000:ℚ) (40268130899938,40526259810519), powerIntervalFromScaled (3121960275977/1644638208000:ℚ) (40440661795312,40700694883683)⟩,⟨powerIntervalFromScaled (1928313564471758527/1000000000000000000:ℚ) (26025301180410,26061121135702), powerIntervalFromScaled (99055214073250433/50000000000000000:ℚ) (27069576593010,27108367368253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (42871853115344,43159075065456), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43055702154218,43345006629794)⟩,⟨powerIntervalFromScaled (2188685786012358527/1000000000000000000:ℚ) (31298124321918,31349517189731), powerIntervalFromScaled (112276772803805433/50000000000000000:ℚ) (32489271256648,32544367984781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (40529001865010,40790011261692), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40696924899367,40959792592319)⟩,⟨powerIntervalFromScaled (194552371296682663/100000000000000000:ℚ) (26364326330831,26401104256723), powerIntervalFromScaled (1998146585588247009/1000000000000000000:ℚ) (27409436404331,27449206675434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3121960275977/1644638208000:ℚ) (40440661795312,40700694883683), powerIntervalFromScaled (195504815033/102789888000:ℚ) (40613592033172,40875537132368)⟩,⟨powerIntervalFromScaled (193668970599702663/100000000000000000:ℚ) (26190132157494,26226417079094), powerIntervalFromScaled (1989721039593147009/1000000000000000000:ℚ) (27241246950565,27280531725527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43055702154218,43345006629794), powerIntervalFromScaled (33534336529/17131648000:ℚ) (43239977108111,43531372588242)⟩,⟨powerIntervalFromScaled (219819374188762663/100000000000000000:ℚ) (31496367753581,31548372587519), powerIntervalFromScaled (2255304585180547009/1000000000000000000:ℚ) (32695359531472,32751103547368)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40696924899367,40959792592319), powerIntervalFromScaled (784238113061/411159552000:ℚ) (40865223819538,41129957192802)⟩,⟨powerIntervalFromScaled (488348828968502157/250000000000000000:ℚ) (26519847887642,26557067373314), powerIntervalFromScaled (1003125658460798209/500000000000000000:ℚ) (27571527684230,27611767256960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (195504815033/102789888000:ℚ) (40613592033172,40875537132368), powerIntervalFromScaled (3134193805079/1644638208000:ℚ) (40786921754240,41050786708030)⟩,⟨powerIntervalFromScaled (486265507313627157/250000000000000000:ℚ) (26355213616833,26391965710687), powerIntervalFromScaled (999167134222198209/500000000000000000:ℚ) (27413186594108,27452967707517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (43239977108111,43531372588242), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43424678127242,43718173102521)⟩,⟨powerIntervalFromScaled (551925134187102157/250000000000000000:ℚ) (31694978833658,31747598573471), powerIntervalFromScaled (1132536453946748209/500000000000000000:ℚ) (32901838772712,32958233183530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (40865223819538,41129957192802), powerIntervalFromScaled (392860663373/205579776000:ℚ) (41033898753629,41300505201021)⟩,⟨powerIntervalFromScaled (490315180521899851/250000000000000000:ℚ) (26675533107613,26713195935035), powerIntervalFromScaled (1007175045962924771/500000000000000000:ℚ) (27733798785275,27774509556818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3134193805079/1644638208000:ℚ) (40786921754240,41050786708030), powerIntervalFromScaled (314031056963/164463820800:ℚ) (40960651099013,41226443761885)⟩,⟨powerIntervalFromScaled (488357628889449851/250000000000000000:ℚ) (26520543981824,26557765446822), powerIntervalFromScaled (1003471974006124771/500000000000000000:ℚ) (27585393910214,27625673693644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43424678127242,43718173102521), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43609805361589,43905408334097)⟩,⟨powerIntervalFromScaled (554301538214499851/250000000000000000:ℚ) (31893956129365,31947193709045), powerIntervalFromScaled (1137420202616724771/500000000000000000:ℚ) (33108707520090,33165755427233)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (41033898753629,41300505201021), powerIntervalFromScaled (262401513477/137053184000:ℚ) (41202949829546,41471436754647)⟩,⟨powerIntervalFromScaled (492279977942724211/250000000000000000:ℚ) (26831380298067,26869488240830), powerIntervalFromScaled (252805361169829003/125000000000000000:ℚ) (27896247968584,27937431827574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (314031056963/164463820800:ℚ) (40960651099013,41226443761885), powerIntervalFromScaled (3146427334181/1644638208000:ℚ) (41134780207763,41402508444910)⟩,⟨powerIntervalFromScaled (490448786577324211/250000000000000000:ℚ) (26686121682064,26723814710037), powerIntervalFromScaled (251943757298116503/125000000000000000:ℚ) (27757867291616,27798648069496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43609805361589,43905408334097), powerIntervalFromScaled (107939944329/54821273600:ℚ) (43795358960888,44093078444183)⟩,⟨powerIntervalFromScaled (556677643141724211/250000000000000000:ℚ) (32093298213610,32147156561391), powerIntervalFromScaled (285575882289029003/125000000000000000:ℚ) (33315964318989,33373668818104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (41202949829546,41471436754647), powerIntervalFromScaled (197171938529/102789888000:ℚ) (41372377175000,41642751991138)⟩,⟨powerIntervalFromScaled (988486432588856227/500000000000000000:ℚ) (26987387772574,27025942595900), powerIntervalFromScaled (507632422018415509/250000000000000000:ℚ) (28058873501488,28100532328011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3146427334181/1644638208000:ℚ) (41134780207763,41402508444910), powerIntervalFromScaled (788136024683/411159552000:ℚ) (41309309220540,41578980907843)⟩,⟨powerIntervalFromScaled (985077951499706227/500000000000000000:ℚ) (26851945153285,26890111929013), powerIntervalFromScaled (506038144936040509/250000000000000000:ℚ) (27930605137145,27971889226753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (43795358960888,44093078444183), powerIntervalFromScaled (405562375529/205579776000:ℚ) (43981339074640,44281183593733)⟩,⟨powerIntervalFromScaled (1118106889155956227/500000000000000000:ℚ) (32293003664933,32347485703291), powerIntervalFromScaled (573593212083290509/250000000000000000:ℚ) (33523607720374,33581971901352)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (41372377175000,41642751991138), powerIntervalFromScaled (790170967801/411159552000:ℚ) (41542180917503,41814451047745)⟩,⟨powerIntervalFromScaled (1984819562651856439/1000000000000000000:ℚ) (27143553850904,27182557311649), powerIntervalFromScaled (2038610467020448127/1000000000000000000:ℚ) (28221673657490,28263809323091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (788136024683/411159552000:ℚ) (41309309220540,41578980907843), powerIntervalFromScaled (3158660863283/1644638208000:ℚ) (41484238277170,41755861301188)⟩,⟨powerIntervalFromScaled (1978512767205856439/1000000000000000000:ℚ) (27018012837298,27056655538511), powerIntervalFromScaled (2032751492364748127/1000000000000000000:ℚ) (28103605851676,28145395563148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (43981339074640,44281183593733), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44167745852104,44469723943452)⟩,⟨powerIntervalFromScaled (2245715752615856439/1000000000000000000:ℚ) (32493071067461,32548179713118), powerIntervalFromScaled (2304137756591148127/1000000000000000000:ℚ) (33731636280761,33790663227736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (41542180917503,41814451047745), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41712361184371,41986534061507)⟩,⟨powerIntervalFromScaled (1992659984626286627/1000000000000000000:ℚ) (27299876858972,27339330705633), powerIntervalFromScaled (2046685205243112609/1000000000000000000:ℚ) (28384646716208,28427261083893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3158660863283/1644638208000:ℚ) (41484238277170,41755861301188), powerIntervalFromScaled (1582388813917/822319104000:ℚ) (41659567517254,41933149775209)⟩,⟨powerIntervalFromScaled (1986865720592986627/1000000000000000000:ℚ) (27184323181943,27223443979326), powerIntervalFromScaled (2041346776613312609/1000000000000000000:ℚ) (28276867846065,28319165482394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44167745852104,44469723943452), powerIntervalFromScaled (271425029413/137053184000:ℚ) (44354579442302,44658699653789)⟩,⟨powerIntervalFromScaled (2255216478086386627/1000000000000000000:ℚ) (32693499010854,32749237174776), powerIntervalFromScaled (2313901764471312609/1000000000000000000:ℚ) (33940048562151,33999741353499)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41712361184371,41986534061507), powerIntervalFromScaled (793137395171/411159552000:ℚ) (41882918102724,42159001169258)⟩,⟨powerIntervalFromScaled (2000494111621829703/1000000000000000000:ℚ) (27456355128775,27496261101498), powerIntervalFromScaled (2054753881879963867/1000000000000000000:ℚ) (28547790963327,28590885887573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1582388813917/822319104000:ℚ) (41659567517254,41933149775209), powerIntervalFromScaled (634178878477/328927641600:ℚ) (41835297080175,42110846479936)⟩,⟨powerIntervalFromScaled (1995214744910129703/1000000000000000000:ℚ) (27350874641009,27390475698205), powerIntervalFromScaled (2049938412947763867/1000000000000000000:ℚ) (28450389537099,28493197394138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (44354579442302,44658699653789), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44541839994021,44848110884944)⟩,⟨powerIntervalFromScaled (2264715937414929703/1000000000000000000:ℚ) (32894286090236,32950656677634), powerIntervalFromScaled (2323664853448563867/1000000000000000000:ℚ) (34148843131985,34209204840326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (41882918102724,42159001169258), powerIntervalFromScaled (99327576107/51394944000:ℚ) (42053851799487,42331852507623)⟩,⟨powerIntervalFromScaled (502080481061879879/250000000000000000:ℚ) (27612986998366,27653346828955), powerIntervalFromScaled (2062816476162870821/1000000000000000000:ℚ) (28711104690556,28754682017314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (634178878477/328927641600:ℚ) (41835297080175,42110846479936), powerIntervalFromScaled (397126394617/205579776000:ℚ) (42011427105095,42288951565165)⟩,⟨powerIntervalFromScaled (500889955498154879/250000000000000000:ℚ) (27517665674218,27557749147832), powerIntervalFromScaled (2058526381917070821/1000000000000000000:ℚ) (28624169347455,28667489713920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44541839994021,44848110884944), powerIntervalFromScaled (40871271271/20557977600:ℚ) (44729527655811,45037957796864)⟩,⟨powerIntervalFromScaled (568553528344304879/250000000000000000:ℚ) (33095430906177,33152436816512), powerIntervalFromScaled (2333427005086970821/1000000000000000000:ℚ) (34358018563101,34419052255297)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (42053851799487,42331852507623), powerIntervalFromScaled (398793518113/205579776000:ℚ) (42396850034972,42678708421659)⟩,⟨powerIntervalFromScaled (2006827469067463511/1000000000000000000:ℚ) (27583061890660,27623334910758), powerIntervalFromScaled (2088234988279671391/1000000000000000000:ℚ) (29227881934984,29272994530154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397126394617/205579776000:ℚ) (42011427105095,42288951565165), powerIntervalFromScaled (1594622343019/822319104000:ℚ) (42364889096474,42646387475142)⟩,⟨powerIntervalFromScaled (2002584999628263511/1000000000000000000:ℚ) (27498165743048,27538192740794), powerIntervalFromScaled (2085002893627971391/1000000000000000000:ℚ) (29162010810409,29206926974523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (44729527655811,45037957796864), powerIntervalFromScaled (820575762601/411159552000:ℚ) (45106184902629,45418959301543)⟩,⟨powerIntervalFromScaled (2274395054699863511/1000000000000000000:ℚ) (33099266467293,33156284509550), powerIntervalFromScaled (2362260076268071391/1000000000000000000:ℚ) (34978161948695,35041198629054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (42396850034972,42678708421659), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42741356902348,43027102892493)⟩,⟨powerIntervalFromScaled (1011181583546050849/500000000000000000:ℚ) (27894646229307,27935825417011), powerIntervalFromScaled (2104406520879769141/1000000000000000000:ℚ) (29558161599720,29604262324257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1594622343019/822319104000:ℚ) (42364889096474,42646387475142), powerIntervalFromScaled (160073910757/82231910400:ℚ) (42719954600294,43005458698840)⟩,⟨powerIntervalFromScaled (1009583536621150849/500000000000000000:ℚ) (27830455689360,27871447782057), powerIntervalFromScaled (2102242101514469141/1000000000000000000:ℚ) (29513889130278,29559857090381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (45106184902629,45418959301543), powerIntervalFromScaled (137287683297/68526592000:ℚ) (45484552366473,45801705442426)⟩,⟨powerIntervalFromScaled (1146648326928900849/500000000000000000:ℚ) (33500705501199,33558996830721), powerIntervalFromScaled (2381866775873069141/1000000000000000000:ℚ) (35401845206901,35466259470530)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42741356902348,43027102892493), powerIntervalFromScaled (401759945483/205579776000:ℚ) (43087373410058,43377037005726)⟩,⟨powerIntervalFromScaled (407574634918337951/200000000000000000:ℚ) (28206807490943,28248899557467), powerIntervalFromScaled (2120553449767688829/1000000000000000000:ℚ) (29889097104287,29936193259063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160073910757/82231910400:ℚ) (42719954600294,43005458698840), powerIntervalFromScaled (1606855872121/822319104000:ℚ) (43076624721977,43366166426254)⟩,⟨powerIntervalFromScaled (407146588877257951/200000000000000000:ℚ) (28163667537439,28205633148309), powerIntervalFromScaled (2119466391820488829/1000000000000000000:ℚ) (29866781327996,29913810191692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (45484552366473,45801705442426), powerIntervalFromScaled (826876436963/411159552000:ℚ) (45864631227339,46186197490157)⟩,⟨powerIntervalFromScaled (462438544200837951/200000000000000000:ℚ) (33903540063984,33963116082740), powerIntervalFromScaled (2401469498210788829/1000000000000000000:ℚ) (35827037563075,35892841671073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (43087373410058,43377037005726), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1026678670502787231/500000000000000000:ℚ) (28519532697054,28562544287451), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606855872121/822319104000:ℚ) (43076624721977,43366166426254), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1026141236098737231/500000000000000000:ℚ) (28497789270474,28540736766823), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (45864631227339,46186197490157), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46246422661527,46572436711448)⟩,⟨powerIntervalFromScaled (1165541561366837231/500000000000000000:ℚ) (34307759239443,34368631303591), powerIntervalFromScaled (2421068099402007491/1000000000000000000:ℚ) (36253727822875,36320933990129)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T2Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T2Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T2Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T2Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T2Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T2Pack4Fast.wy smallRowParametersB8T2Pack4Fast.wz smallRowParametersB8T2Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T3Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(4869572273129/8000000000000:ℚ),(4574060273129/8000000000000:ℚ),(8757/40000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (2414697937/12848736000:ℚ) (257078210056,261411833610)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (257078210056,261411833610), powerIntervalFromScaled (1595946611/5139494400:ℚ) (772137306099,781220365739)⟩,⟨powerIntervalFromScaled (223626755954310057/500000000000000000:ℚ) (3092126970003,3097342744384), powerIntervalFromScaled (699110287804397333/1000000000000000000:ℚ) (5932481300310,5936930859970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435), powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364)⟩,⟨powerIntervalFromScaled (213142438823060057/500000000000000000:ℚ) (2882952635539,2888106040339), powerIntervalFromScaled (684473309733297333/1000000000000000000:ℚ) (5752173605320,5756743056584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235)⟩,⟨powerIntervalFromScaled (206200371179510057/500000000000000000:ℚ) (2747011421704,2752112696559), powerIntervalFromScaled (678792703011597333/1000000000000000000:ℚ) (5682669235931,5687282750470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (772137306099,781220365739), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1145606435257,1156996609694)⟩,⟨powerIntervalFromScaled (303610239281008537/500000000000000000:ℚ) (4830187936233,4835237709977), powerIntervalFromScaled (73061764664343311/100000000000000000:ℚ) (6326488265928,6330648787402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462)⟩,⟨powerIntervalFromScaled (292125987042608537/500000000000000000:ℚ) (4566001551692,4571144309803), powerIntervalFromScaled (70978593399403311/100000000000000000:ℚ) (6065089303002,6069445655462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405)⟩,⟨powerIntervalFromScaled (282411209895458537/500000000000000000:ℚ) (4346203515421,4351406959270), powerIntervalFromScaled (69598099217363311/100000000000000000:ℚ) (5893785711925,5898261672370)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1145606435257,1156996609694), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (644622573035795661/1000000000000000000:ℚ) (5270247031615,5275096386054), powerIntervalFromScaled (765994480006702759/1000000000000000000:ℚ) (6778258625474,6782044505618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (620462098947395661/1000000000000000000:ℚ) (4984602299489,4989588044192), powerIntervalFromScaled (743137990477002759/1000000000000000000:ℚ) (6485254383599,6489288355984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (594467370641395661/1000000000000000000:ℚ) (4682923063498,4688027302889), powerIntervalFromScaled (723789457144902759/1000000000000000000:ℚ) (6240425511566,6244652251479)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (381364945/822319104:ℚ) (1858651022853,1872987379907)⟩,⟨powerIntervalFromScaled (86442178317174271/125000000000000000:ℚ) (5838975431529,5843488162836), powerIntervalFromScaled (188277559966489257/250000000000000000:ℚ) (6612590824955,6616519263436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172)⟩,⟨powerIntervalFromScaled (83387423276361771/125000000000000000:ℚ) (5540436736760,5545136602543), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818)⟩,⟨powerIntervalFromScaled (79678973668286771/125000000000000000:ℚ) (5184709345292,5189601929461), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1858651022853,1872987379907), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2138269420663,2153384094210)⟩,⟨powerIntervalFromScaled (348079272087699461/500000000000000000:ℚ) (5895979115624,5900453589302), powerIntervalFromScaled (378676190054615701/500000000000000000:ℚ) (6666994582301,6670876855424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172), powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518)⟩,⟨powerIntervalFromScaled (335831211022299461/500000000000000000:ℚ) (5595804621147,5600471487912), powerIntervalFromScaled (366491579076165701/500000000000000000:ℚ) (6356389591080,6360526711491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382)⟩,⟨powerIntervalFromScaled (319028947729099461/500000000000000000:ℚ) (5192139657747,5197028566574), powerIntervalFromScaled (351690928896265701/500000000000000000:ℚ) (5985430128612,5989842976565)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2138269420663,2153384094210), powerIntervalFromScaled (104792247793/205579776000:ℚ) (2286092510967,2301549465342)⟩,⟨powerIntervalFromScaled (142306244055087449/200000000000000000:ℚ) (6086855966451,6091196619675), powerIntervalFromScaled (743513021908774511/1000000000000000000:ℚ) (6490029083796,6494059163302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844)⟩,⟨powerIntervalFromScaled (137417981305047449/200000000000000000:ℚ) (5784277908834,5788826599337), powerIntervalFromScaled (719071112378874511/1000000000000000000:ℚ) (6181172333189,6185443675230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2886267904352,2902691333364)⟩,⟨powerIntervalFromScaled (130283406694647449/200000000000000000:ℚ) (5351473526198,5356279984799), powerIntervalFromScaled (685522509562074511/1000000000000000000:ℚ) (5765040001544,5769601163342)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (104792247793/205579776000:ℚ) (2286092510967,2301549465342), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2439299980103,2455065525993)⟩,⟨powerIntervalFromScaled (710356849291745551/1000000000000000000:ℚ) (6072206880737,6076558111947), powerIntervalFromScaled (46390263832617401/62500000000000000:ℚ) (6473879847339,6477923073218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040)⟩,⟨powerIntervalFromScaled (686027021687045551/1000000000000000000:ℚ) (5771230079684,5775787238697), powerIntervalFromScaled (44865621765654901/62500000000000000:ℚ) (6165865884881,6170148616523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2886267904352,2902691333364), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246)⟩,⟨powerIntervalFromScaled (648218772166445551/1000000000000000000:ℚ) (5313190251315,5318017149473), powerIntervalFromScaled (42639167623961151/62500000000000000:ℚ) (5724653508859,5729240551813)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2439299980103,2455065525993), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2761988908145,2778263467212)⟩,⟨powerIntervalFromScaled (172901995305771751/250000000000000000:ℚ) (5839844447201,5844356601249), powerIntervalFromScaled (23504409922956779/31250000000000000:ℚ) (6600181901746,6604120780307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040), powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748)⟩,⟨powerIntervalFromScaled (166918343717371751/250000000000000000:ℚ) (5547391992142,5552087756069), powerIntervalFromScaled (11372676446508077/15625000000000000:ℚ) (6291576375382,6295763962579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249)⟩,⟨powerIntervalFromScaled (156347999754846751/250000000000000000:ℚ) (5042480309958,5047440274472), powerIntervalFromScaled (10782586705964327/15625000000000000:ℚ) (5821101822288,5825626385260)⟩⟩])

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2761988908145,2778263467212), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3106571021589,3123198857199)⟩,⟨powerIntervalFromScaled (136490784302818207/200000000000000000:ℚ) (5727435195405,5732020468829), powerIntervalFromScaled (742708052653757037/1000000000000000000:ℚ) (6479782004267,6483820432158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351)⟩,⟨powerIntervalFromScaled (131829543259778207/200000000000000000:ℚ) (5444366045279,5449121279886), powerIntervalFromScaled (718799908585257037/1000000000000000000:ℚ) (6177771950284,6182045827269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3809700283682,3826524962779)⟩,⟨powerIntervalFromScaled (122424262191218207/200000000000000000:ℚ) (4887159760125,4892186723091), powerIntervalFromScaled (676544399111957037/1000000000000000000:ℚ) (5655233879602,5659864452191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3106571021589,3123198857199), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3473270861798,3490082850365)⟩,⟨powerIntervalFromScaled (668730804442933409/1000000000000000000:ℚ) (5560212480186,5564900650458), powerIntervalFromScaled (728742946647616351/1000000000000000000:ℚ) (6302822575839,6307001474603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286)⟩,⟨powerIntervalFromScaled (646290172550833409/1000000000000000000:ℚ) (5290146676897,5294985687411), powerIntervalFromScaled (705450592367516351/1000000000000000000:ℚ) (6011126530172,6015521319091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3809700283682,3826524962779), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445)⟩,⟨powerIntervalFromScaled (594244435334933409/1000000000000000000:ℚ) (4680361523618,4685466652168), powerIntervalFromScaled (658430020438316351/1000000000000000000:ℚ) (5435721002605,5440481100966)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3473270861798,3490082850365), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681)⟩,⟨powerIntervalFromScaled (304658669285420491/500000000000000000:ℚ) (4854538067272,4859578208906), powerIntervalFromScaled (726202952158285881/1000000000000000000:ℚ) (6270802925908,6275006486084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286), powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941)⟩,⟨powerIntervalFromScaled (294667105572420491/500000000000000000:ℚ) (4624054684816,4629178848283), powerIntervalFromScaled (703764735493185881/1000000000000000000:ℚ) (5990183361733,5994592881100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063)⟩,⟨powerIntervalFromScaled (263208879316320491/500000000000000000:ℚ) (3921935982211,3927210671132), powerIntervalFromScaled (651701240002685881/1000000000000000000:ℚ) (5354879665467,5359684286438)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (350151194825462769/500000000000000000:ℚ) (5947243274325,5951682666788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (340151631647062769/500000000000000000:ℚ) (5701125569110,5705727501345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (308655278190212769/500000000000000000:ℚ) (4947712834923,4952714508422)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (434529073097/1000000000000:ℚ) (2964643216095,2969823489011)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360), powerIntervalFromScaled (33182430503/25697472000:ℚ) (17458976743741,17503663853624)⟩,⟨powerIntervalFromScaled (28813560993418207/200000000000000000:ℚ) (592363746241,594772567920), powerIntervalFromScaled (568516423700485881/1000000000000000000:ℚ) (4387729152905,4392922330303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913)⟩,⟨powerIntervalFromScaled (21366858206618207/200000000000000000:ℚ) (382970312491,384768547429), powerIntervalFromScaled (505409401829385881/1000000000000000000:ℚ) (3695727008721,3701013166240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983)⟩,⟨powerIntervalFromScaled (59686769685538207/200000000000000000:ℚ) (1713770658219,1718116789565), powerIntervalFromScaled (742977988136385881/1000000000000000000:ℚ) (6483217655446,6487253286870)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (33182430503/25697472000:ℚ) (17458976743741,17503663853624), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (46169229862774271/125000000000000000:ℚ) (2338954639859,2343839292699), powerIntervalFromScaled (13682352352870577/15625000000000000:ℚ) (8239323302808,8241614888198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (38336266665411771/125000000000000000:ℚ) (1783368120590,1787788557509), powerIntervalFromScaled (6110479221299351/7812500000000000:ℚ) (6987688186063,6991285553931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (67817155160524271/125000000000000000:ℚ) (4098342498513,4103595182002), powerIntervalFromScaled (33424391186631779/31250000000000000:ℚ) (11029427597802,11030981708685)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23338376084758,23429284789600)⟩,⟨powerIntervalFromScaled (678203926070395661/1000000000000000000:ℚ) (5675480538396,5680098540953), powerIntervalFromScaled (968103602492402759/1000000000000000000:ℚ) (9538145935107,9538793584261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391)⟩,⟨powerIntervalFromScaled (585414251421395661/1000000000000000000:ℚ) (4579257606831,4584396211838), powerIntervalFromScaled (857538016571502759/1000000000000000000:ℚ) (7991635508547,7994208568566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206)⟩,⟨powerIntervalFromScaled (870522392105495661/1000000000000000000:ℚ) (8168758731939,8171131609637), powerIntervalFromScaled (1171857977153002759/1000000000000000000:ℚ) (12598671250810,12602857002382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23338376084758,23429284789600), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25504425942483,25614197966588)⟩,⟨powerIntervalFromScaled (400688874003608537/500000000000000000:ℚ) (7239789503454,7243148027620), powerIntervalFromScaled (111387117391213311/100000000000000000:ℚ) (11700941111155,11703584463916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331)⟩,⟨powerIntervalFromScaled (345866037217658537/500000000000000000:ℚ) (5841372990718,5845884128953), powerIntervalFromScaled (98503516498643311/100000000000000000:ℚ) (9782456904644,9782765860299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474)⟩,⟨powerIntervalFromScaled (501687879315058537/500000000000000000:ℚ) (10049209884034,10049280820939), powerIntervalFromScaled (132754652040073311/100000000000000000:ℚ) (15109039222616,15118008584281)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25504425942483,25614197966588), powerIntervalFromScaled (9475456273/6046464000:ℚ) (26626561091154,26746445005279)⟩,⟨powerIntervalFromScaled (972557416200459881/1000000000000000000:ℚ) (9602222974235,9602782650900), powerIntervalFromScaled (1144082609337897333/1000000000000000000:ℚ) (12166068394325,12169498961561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779)⟩,⟨powerIntervalFromScaled (844844399156059881/1000000000000000000:ℚ) (7819663650127,7822425683784), powerIntervalFromScaled (1005644775887897333/1000000000000000000:ℚ) (10082328848972,10082447722910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716)⟩,⟨powerIntervalFromScaled (1184306277152759881/1000000000000000000:ℚ) (12794085564662,12798619507368), powerIntervalFromScaled (1362746384281597333/1000000000000000000:ℚ) (15696100409573,15706279183977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (9475456273/6046464000:ℚ) (26626561091154,26746445005279), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27774894201863,27905352709298)⟩,⟨powerIntervalFromScaled (1036719650306374001/1000000000000000000:ℚ) (10539320771633,10540116881044), powerIntervalFromScaled (1214542387493760869/1000000000000000000:ℚ) (13272638848603,13278043509315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845)⟩,⟨powerIntervalFromScaled (899515130634074001/1000000000000000000:ℚ) (8568631028648,8570531899102), powerIntervalFromScaled (1066189663348460869/1000000000000000000:ℚ) (10978531956615,10980005868171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501)⟩,⟨powerIntervalFromScaled (1253369951002174001/1000000000000000000:ℚ) (13895185121451,13901759571073), powerIntervalFromScaled (1438212830614060869/1000000000000000000:ℚ) (16978078146622,16991006393543)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27774894201863,27905352709298), powerIntervalFromScaled (55794477001/34263296000:ℚ) (28949516773321,29091019375892)⟩,⟨powerIntervalFromScaled (275213407443629767/250000000000000000:ℚ) (11502286501209,11504601692958), powerIntervalFromScaled (321257220604480251/250000000000000000:ℚ) (14409363649863,14416934649572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986)⟩,⟨powerIntervalFromScaled (238462633951529767/250000000000000000:ℚ) (9333996515367,9334920308269), powerIntervalFromScaled (281611685906830251/250000000000000000:ℚ) (11893860464622,11896827154780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109)⟩,⟨powerIntervalFromScaled (330605586754054767/250000000000000000:ℚ) (15024165290159,15032962491758), powerIntervalFromScaled (378430988609905251/250000000000000000:ℚ) (18291940547522,18307831450043)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (28949516773321,29091019375892), powerIntervalFromScaled (337917199187/205579776000:ℚ) (29546714808300,29693917622152)⟩,⟨powerIntervalFromScaled (595983261322636927/500000000000000000:ℚ) (12914804277239,12919555470470), powerIntervalFromScaled (1294565829544842107/1000000000000000000:ℚ) (14565398686738,14573277376735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27923918088493,28055765214531)⟩,⟨powerIntervalFromScaled (517428213837636927/500000000000000000:ℚ) (10511741403357,10512495819943), powerIntervalFromScaled (1130750588782742107/1000000000000000000:ℚ) (11960111671627,11963190443805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458)⟩,⟨powerIntervalFromScaled (709235185187386927/500000000000000000:ℚ) (16639665515331,16651853964148), powerIntervalFromScaled (1525779866675442107/1000000000000000000:ℚ) (18504532879287,18520916211634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (337917199187/205579776000:ℚ) (29546714808300,29693917622152), powerIntervalFromScaled (21316721023/12848736000:ℚ) (30150518876005,30303541786523)⟩,⟨powerIntervalFromScaled (612333514656260057/500000000000000000:ℚ) (13434110161100,13439814269806), powerIntervalFromScaled (1329142425264406491/1000000000000000000:ℚ) (15135503486700,15144526669714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27923918088493,28055765214531), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012)⟩,⟨powerIntervalFromScaled (531193678665910057/500000000000000000:ℚ) (10921548412605,10922932935059), powerIntervalFromScaled (1160014917013306491/1000000000000000000:ℚ) (12413635694723,12417495771748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643)⟩,⟨powerIntervalFromScaled (726822315153810057/500000000000000000:ℚ) (17244082697544,17257599286177), powerIntervalFromScaled (1562879817276406491/1000000000000000000:ℚ) (19163554990003,19181487016677)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (30150518876005,30303541786523), powerIntervalFromScaled (114739291183/68526592000:ℚ) (30760940020050,30919903738256)⟩,⟨powerIntervalFromScaled (1257355662940375209/1000000000000000000:ℚ) (13959595010050,13966292813641), powerIntervalFromScaled (1363716182987101391/1000000000000000000:ℚ) (15712373702660,15722586458138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422)⟩,⟨powerIntervalFromScaled (1089828810556175209/1000000000000000000:ℚ) (11334878314921,11336920795782), powerIntervalFromScaled (1189197066903701391/1000000000000000000:ℚ) (12871119086915,12875791473935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711)⟩,⟨powerIntervalFromScaled (1488811101106575209/1000000000000000000:ℚ) (17855079549298,17869969770349), powerIntervalFromScaled (1599981287332601391/1000000000000000000:ℚ) (19829787287787,19849318159970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (114739291183/68526592000:ℚ) (30760940020050,30919903738256), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31377989200718,31543015258125)⟩,⟨powerIntervalFromScaled (645015513615167077/500000000000000000:ℚ) (14491138596344,14498870548639), powerIntervalFromScaled (139828556864028169/100000000000000000:ℚ) (16295887219099,16307334297403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823)⟩,⟨powerIntervalFromScaled (558589614315467077/500000000000000000:ℚ) (11751593426073,11754321232823), powerIntervalFromScaled (121829533111008169/100000000000000000:ℚ) (13332420693881,13337935891716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502)⟩,⟨powerIntervalFromScaled (761984178017567077/500000000000000000:ℚ) (18472539807512,18488848807957), powerIntervalFromScaled (163708271097798169/100000000000000000:ℚ) (20503111074220,20524290595049)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31377989200718,31543015258125), powerIntervalFromScaled (350518547911/205579776000:ℚ) (32001677296338,32172888039891)⟩,⟨powerIntervalFromScaled (330672939764926909/250000000000000000:ℚ) (15028623945956,15037430174427), powerIntervalFromScaled (1432849084844035531/1000000000000000000:ℚ) (16885925051854,16898650873098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502)⟩,⟨powerIntervalFromScaled (286109271868976909/250000000000000000:ℚ) (12171559497604,12174999513319), powerIntervalFromScaled (1247308040505135531/1000000000000000000:ℚ) (13797402674028,13803790679418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982)⟩,⟨powerIntervalFromScaled (389778750507751909/250000000000000000:ℚ) (19096349970820,19114122551501), powerIntervalFromScaled (1674182559553135531/1000000000000000000:ℚ) (21183410340413,21206287963987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (350518547911/205579776000:ℚ) (32001677296338,32172888039891), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32632015104641,32809533691723)⟩,⟨powerIntervalFromScaled (84708532945010683/62500000000000000:ℚ) (15571937145125,15581857450274), powerIntervalFromScaled (1467405269389490491/1000000000000000000:ℚ) (17482371168065,17496419821092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113)⟩,⟨powerIntervalFromScaled (73225056016248183/62500000000000000:ℚ) (12594645523282,12598824147445), powerIntervalFromScaled (1276233562628490491/1000000000000000000:ℚ) (14265930318599,14273220624615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532)⟩,⟨powerIntervalFromScaled (99640604895848183/62500000000000000:ℚ) (19726399152864,19745679768081), powerIntervalFromScaled (1711279340070390491/1000000000000000000:ℚ) (21870571627993,21895196458503)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32632015104641,32809533691723), powerIntervalFromScaled (356819222273/205579776000:ℚ) (33269013344065,33452963737584)⟩,⟨powerIntervalFromScaled (693982015318097933/500000000000000000:ℚ) (16120967163441,16132041018309), powerIntervalFromScaled (750976346903439859/500000000000000000:ℚ) (18085112321058,18100527562545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780)⟩,⟨powerIntervalFromScaled (599334598045247933/500000000000000000:ℚ) (13020723562100,13025666711538), powerIntervalFromScaled (652535150113239859/500000000000000000:ℚ) (14737871886705,14746093483298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220)⟩,⟨powerIntervalFromScaled (814685527594297933/500000000000000000:ℚ) (20362578946873,20383411704067), powerIntervalFromScaled (874185796885239859/500000000000000000:ℚ) (22564483900596,22590904691550)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (356819222273/205579776000:ℚ) (33269013344065,33452963737584), powerIntervalFromScaled (238929593909/137053184000:ℚ) (33590013453595,33777226486824)⟩,⟨powerIntervalFromScaled (8976275898698313/6250000000000000:ℚ) (16943549017335,16956401332094), powerIntervalFromScaled (375973412210003127/250000000000000000:ℚ) (18119165298061,18134658620762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31612206545291,31779548501929)⟩,⟨powerIntervalFromScaled (7757948152595813/6250000000000000:ℚ) (13700248143870,13706451891085), powerIntervalFromScaled (326031462587628127/250000000000000000:ℚ) (14722338913903,14730529508583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440)⟩,⟨powerIntervalFromScaled (10500681114153313/6250000000000000:ℚ) (21292726053795,21315879505455), powerIntervalFromScaled (437896635400403127/250000000000000000:ℚ) (22624947554547,22651526306506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (238929593909/137053184000:ℚ) (33590013453595,33777226486824), powerIntervalFromScaled (179984779727/102789888000:ℚ) (33912682655043,34103189618589)⟩,⟨powerIntervalFromScaled (36316825227718559/25000000000000000:ℚ) (17227296237907,17240775522921), powerIntervalFromScaled (760493933320067961/500000000000000000:ℚ) (18419939197689,18436126160851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31612206545291,31779548501929), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181)⟩,⟨powerIntervalFromScaled (31372307956958559/25000000000000000:ℚ) (13919775853530,13926397347198), powerIntervalFromScaled (659157297249667961/500000000000000000:ℚ) (14956235115125,14964895023292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027)⟩,⟨powerIntervalFromScaled (42445705399303559/25000000000000000:ℚ) (21620615849041,21644601476728), powerIntervalFromScaled (884977899691967961/500000000000000000:ℚ) (22971389765829,22998878069180)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (33912682655043,34103189618589), powerIntervalFromScaled (723089456089/411159552000:ℚ) (34237022266477,34430854550289)⟩,⟨powerIntervalFromScaled (146913706146865571/100000000000000000:ℚ) (17512432592644,17526548702412), powerIntervalFromScaled (769039447325867129/500000000000000000:ℚ) (18722204078675,18739095252275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32201660383436,32374866197976)⟩,⟨powerIntervalFromScaled (126848846073405571/100000000000000000:ℚ) (14139996949582,14147042520991), powerIntervalFromScaled (666240029710217129/500000000000000000:ℚ) (15190897069307,15200033123991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852)⟩,⟨powerIntervalFromScaled (171554361437845571/100000000000000000:ℚ) (21950000395861,21974829211219), powerIntervalFromScaled (894161455454017129/500000000000000000:ℚ) (23319436913513,23347846567448)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (723089456089/411159552000:ℚ) (34237022266477,34430854550289), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34563033601247,34760222694318)⟩,⟨powerIntervalFromScaled (1485596147551890071/1000000000000000000:ℚ) (17798945132921,17813707880575), powerIntervalFromScaled (194395820927044777/125000000000000000:ℚ) (19025946764287,19043552676823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32201660383436,32374866197976), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603)⟩,⟨powerIntervalFromScaled (1282059959247790071/1000000000000000000:ℚ) (14360896419952,14368372339954), powerIntervalFromScaled (168327757380607277/125000000000000000:ℚ) (15426309374237,15435928346397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053)⟩,⟨powerIntervalFromScaled (1733255016724490071/1000000000000000000:ℚ) (22280866937888,22306549908833), powerIntervalFromScaled (225835963386232277/125000000000000000:ℚ) (23669075991692,23698418751634)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34563033601247,34760222694318), powerIntervalFromScaled (729390130451/411159552000:ℚ) (34890717968019,35091295458097)⟩,⟨powerIntervalFromScaled (751025057852018967/500000000000000000:ℚ) (18086821055362,18102240212663), powerIntervalFromScaled (1572250721270062883/1000000000000000000:ℚ) (19331154220689,19349485359148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238)⟩,⟨powerIntervalFromScaled (647803321515668967/500000000000000000:ℚ) (14582459409119,14590371888210), powerIntervalFromScaled (1360740409184162883/1000000000000000000:ℚ) (15662456782036,15672565380622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073)⟩,⟨powerIntervalFromScaled (875481133971668967/500000000000000000:ℚ) (22613202846727,22639750897444), powerIntervalFromScaled (1825050020667662883/1000000000000000000:ℚ) (24020294120857,24050581698425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (729390130451/411159552000:ℚ) (34890717968019,35091295458097), powerIntervalFromScaled (45783779227/25697472000:ℚ) (35220076670811,35424074244107)⟩,⟨powerIntervalFromScaled (1518498815904193181/1000000000000000000:ℚ) (18376047698095,18392132995421), powerIntervalFromScaled (794665597154465059/500000000000000000:ℚ) (19637813553308,19656880363137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238), powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972)⟩,⟨powerIntervalFromScaled (1309128343011193181/1000000000000000000:ℚ) (14804671214379,14813026402786), powerIntervalFromScaled (687417463747715059/500000000000000000:ℚ) (15899324195527,15909929067544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695)⟩,⟨powerIntervalFromScaled (1768665214628093181/1000000000000000000:ℚ) (22946995618970,22974419629912), powerIntervalFromScaled (921704843083865059/500000000000000000:ℚ) (24373078544989,24404322607976)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (35220076670811,35424074244107), powerIntervalFromScaled (245230268271/137053184000:ℚ) (35551111009031,35758560449935)⟩,⟨powerIntervalFromScaled (1534942099733818233/1000000000000000000:ℚ) (18666612537145,18683373663487), powerIntervalFromScaled (401601956589057311/250000000000000000:ℚ) (19945912003345,19965724888425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840)⟩,⟨powerIntervalFromScaled (1322624891795918233/1000000000000000000:ℚ) (15027517282224,15036321269996), powerIntervalFromScaled (347226358361682311/250000000000000000:ℚ) (16136896664738,16148004395313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078)⟩,⟨powerIntervalFromScaled (1786363705000518233/1000000000000000000:ℚ) (23282232873310,23310543681200), powerIntervalFromScaled (465441634967632311/250000000000000000:ℚ) (24727416628741,24759628801090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (245230268271/137053184000:ℚ) (35551111009031,35758560449935), powerIntervalFromScaled (369420570997/205579776000:ℚ) (35883822277513,36094755468304)⟩,⟨powerIntervalFromScaled (1551379820347728271/1000000000000000000:ℚ) (18958503182981,18975949785947), powerIntervalFromScaled (64939218357186771/40000000000000000:ℚ) (20255436944409,20276006267026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856)⟩,⟨powerIntervalFromScaled (1336096123647128271/1000000000000000000:ℚ) (15250983204908,15260242022004), powerIntervalFromScaled (56118069931394771/40000000000000000:ℚ) (16375159383552,16386776496004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791)⟩,⟨powerIntervalFromScaled (1804057588881628271/1000000000000000000:ℚ) (23618902347782,23648110745614), powerIntervalFromScaled (75204816791134771/40000000000000000:ℚ) (25083295854728,25116487716510)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (35883822277513,36094755468304), powerIntervalFromScaled (29679659167/16446382080:ℚ) (36218211766554,36432660687117)⟩,⟨powerIntervalFromScaled (31356236648890743/20000000000000000:ℚ) (19251707377182,19269849062986), powerIntervalFromScaled (820274467605420263/500000000000000000:ℚ) (20566375879284,20587711960114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042)⟩,⟨powerIntervalFromScaled (26990837488974743/20000000000000000:ℚ) (15475054717095,15484774333478), powerIntervalFromScaled (708486847501670263/500000000000000000:ℚ) (16614097686474,16626230642387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849)⟩,⟨powerIntervalFromScaled (36434934353232743/20000000000000000:ℚ) (23956991897061,23987108634100), powerIntervalFromScaled (949235582792020263/500000000000000000:ℚ) (25440703820916,25474886908312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (29679659167/16446382080:ℚ) (36218211766554,36432660687117), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36554280761944,36772277489491)⟩,⟨powerIntervalFromScaled (1584237992238556541/1000000000000000000:ℚ) (19546212989219,19565059322691), powerIntervalFromScaled (414403275003555017/250000000000000000:ℚ) (20878716436812,20900829554896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454)⟩,⟨powerIntervalFromScaled (1362961981678156541/1000000000000000000:ℚ) (15699717692649,15709904018382), powerIntervalFromScaled (357742774577630017/250000000000000000:ℚ) (16853697045502,16866352244796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744)⟩,⟨powerIntervalFromScaled (1839430944271756541/1000000000000000000:ℚ) (24296489489876,24327525271669), powerIntervalFromScaled (479204654659880017/250000000000000000:ℚ) (25799628238074,25834814043355)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36554280761944,36772277489491), powerIntervalFromScaled (748292153537/411159552000:ℚ) (36892030545006,37113607253795)⟩,⟨powerIntervalFromScaled (1600658157432122763/1000000000000000000:ℚ) (19842008013364,19861568517951), powerIntervalFromScaled (1674672799757253797/1000000000000000000:ℚ) (21192446368876,21215346761603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217)⟩,⟨powerIntervalFromScaled (1376356284378522763/1000000000000000000:ℚ) (15924958141549,15935617026892), powerIntervalFromScaled (1444943784599453797/1000000000000000000:ℚ) (17093943067128,17107126848137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482)⟩,⟨powerIntervalFromScaled (1857110123156522763/1000000000000000000:ℚ) (24637383206511,24669348694891), powerIntervalFromScaled (1935162621925953797/1000000000000000000:ℚ) (26160056927328,26196256898843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (748292153537/411159552000:ℚ) (36892030545006,37113607253795), powerIntervalFromScaled (22101249727/12092928000:ℚ) (37231462392630,37456651353685)⟩,⟨powerIntervalFromScaled (1617072187188698077/1000000000000000000:ℚ) (20139080565707,20159364723476), powerIntervalFromScaled (211465985304006947/125000000000000000:ℚ) (21507553547514,21531251410608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550)⟩,⟨powerIntervalFromScaled (1389724623130398077/1000000000000000000:ℚ) (16150762206891,16161899442402), powerIntervalFromScaled (182361447739819447/125000000000000000:ℚ) (17334821489439,17348540128992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614)⟩,⟨powerIntervalFromScaled (1874784110245998077/1000000000000000000:ℚ) (24979661236366,25012567049458), powerIntervalFromScaled (244187877503119447/125000000000000000:ℚ) (26521977817803,26559203359960)⟩⟩])

private theorem firstRRRRLRLChecked : firstRRRRLRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (37231462392630,37456651353685), powerIntervalFromScaled (251530942633/137053184000:ℚ) (37572577577303,37801411158140)⟩,⟨powerIntervalFromScaled (1633479942107289053/1000000000000000000:ℚ) (20437418881289,20458436132933), powerIntervalFromScaled (854389098788208497/500000000000000000:ℚ) (21824025962106,21848531449608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797)⟩,⟨powerIntervalFromScaled (1403066840025489053/1000000000000000000:ℚ) (16377116162023,16388737478656), powerIntervalFromScaled (736407159971058497/500000000000000000:ℚ) (17576318179314,17590577892815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270)⟩,⟨powerIntervalFromScaled (1892452762930289053/1000000000000000000:ℚ) (25323311875628,25357168587862), powerIntervalFromScaled (985919829544708497/500000000000000000:ℚ) (26885378944312,26923641417569)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (251530942633/137053184000:ℚ) (37572577577303,37801411158140), powerIntervalFromScaled (1512335992979/822319104000:ℚ) (37743766817490,37974434876117)⟩,⟨powerIntervalFromScaled (1658758232208258527/1000000000000000000:ℚ) (20899729593708,20921895231038), powerIntervalFromScaled (85423914035420433/50000000000000000:ℚ) (21818446668302,21842937860104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797), powerIntervalFromScaled (9789210321/5482127360:ℚ) (35393280191734,35599082058193)⟩,⟨powerIntervalFromScaled (1425259726652758527/1000000000000000000:ℚ) (16755803266308,16768244494091), powerIntervalFromScaled (73547149945800433/50000000000000000:ℚ) (17543798313606,17557984886186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196)⟩,⟨powerIntervalFromScaled (1918992888045058527/1000000000000000000:ℚ) (25842267019628,25877572424242), powerIntervalFromScaled (98609164065815433/50000000000000000:ℚ) (26892203740075,26930485755314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512335992979/822319104000:ℚ) (37743766817490,37974434876117), powerIntervalFromScaled (18943579127/10278988800:ℚ) (37915377367145,38147888031501)⟩,⟨powerIntervalFromScaled (166700020821482663/100000000000000000:ℚ) (21051165004993,21073710031289), powerIntervalFromScaled (1716956129506447009/1000000000000000000:ℚ) (21976330590206,22001227116928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (35393280191734,35599082058193), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454)⟩,⟨powerIntervalFromScaled (143195154563922663/100000000000000000:ℚ) (16870520031340,16883212084149), powerIntervalFromScaled (1477844363201747009/1000000000000000000:ℚ) (17663823909231,17678280863352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190)⟩,⟨powerIntervalFromScaled (192786613203782663/100000000000000000:ℚ) (26016505506297,26052300692385), powerIntervalFromScaled (1981304920075347009/1000000000000000000:ℚ) (27073570015388,27112372264331)⟩⟩]))

private theorem firstRRRRLRRChecked : firstRRRRLRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split firstRRRRLRL firstRRRRLRR

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRRLRLChecked firstRRRRLRRChecked

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388)⟩ ![
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (37915377367145,38147888031501), powerIntervalFromScaled (506212222447/274106368000:ℚ) (38087409384107,38321770794115)⟩,⟨powerIntervalFromScaled (418810140662952157/250000000000000000:ℚ) (21202912792618,21225839565778), powerIntervalFromScaled (862716338526448209/500000000000000000:ℚ) (22134546575108,22159850929690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35705770397895,35914837457796)⟩,⟨powerIntervalFromScaled (359659192453827157/250000000000000000:ℚ) (16985368435534,16998312727297), powerIntervalFromScaled (742369671710498209/500000000000000000:ℚ) (17783994333200,17798723172678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914)⟩,⟨powerIntervalFromScaled (484184496897377157/250000000000000000:ℚ) (26191083218273,26227370827038), powerIntervalFromScaled (995212754016398209/500000000000000000:ℚ) (27255297004868,27294622279559)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (506212222447/274106368000:ℚ) (38087409384107,38321770794115), powerIntervalFromScaled (760893502261/411159552000:ℚ) (38259863025945,38496083333498)⟩,⟨powerIntervalFromScaled (420869819636124851/250000000000000000:ℚ) (21354971525717,21378282398449), powerIntervalFromScaled (866953952586774771/500000000000000000:ℚ) (22293093166663,22318807836853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35705770397895,35914837457796), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197)⟩,⟨powerIntervalFromScaled (361328844980824851/250000000000000000:ℚ) (17100346805905,17113544743106), powerIntervalFromScaled (745813959471724771/500000000000000000:ℚ) (17904307869320,17919310090356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759)⟩,⟨powerIntervalFromScaled (486402109333474851/250000000000000000:ℚ) (26365998727791,26402781394961), powerIntervalFromScaled (999772513299824771/500000000000000000:ℚ) (27437383254136,27477234341140)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324)⟩ ![
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (38259863025945,38496083333498), powerIntervalFromScaled (1524937341703/822319104000:ℚ) (38432738449960,38670825818902)⟩,⟨powerIntervalFromScaled (422929084750624211/250000000000000000:ℚ) (21507339780222,21531037100049), powerIntervalFromScaled (217797724473016503/125000000000000000:ℚ) (22451968915270,22478096383618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197), powerIntervalFromScaled (148024725763/82231910400:ℚ) (36019747991243,36232108553401)⟩,⟨powerIntervalFromScaled (362996839198549211/250000000000000000:ℚ) (17215453476970,17228906458653), powerIntervalFromScaled (187313758654254003/125000000000000000:ℚ) (18024762808864,18040039900053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848)⟩,⟨powerIntervalFromScaled (488619365997674211/250000000000000000:ℚ) (26541250613245,26578530969072), powerIntervalFromScaled (251082932159841503/125000000000000000:ℚ) (27619827314932,27660206995335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524937341703/822319104000:ℚ) (38432738449960,38670825818902), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38606035813188,38845998419295)⟩,⟨powerIntervalFromScaled (849975863609556227/500000000000000000:ℚ) (21660016138792,21684102248049), powerIntervalFromScaled (437713582722340509/250000000000000000:ℚ) (22611172377990,22637715121853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (36019747991243,36232108553401), powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914)⟩,⟨powerIntervalFromScaled (729326340673706227/500000000000000000:ℚ) (17330686790678,17344396208456), powerIntervalFromScaled (376346443462815509/250000000000000000:ℚ) (18145357450482,18160910892816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035)⟩,⟨powerIntervalFromScaled (981672525182406227/500000000000000000:ℚ) (26716837459132,26754618128391), powerIntervalFromScaled (504445195415840509/250000000000000000:ℚ) (27802627745045,27843538794453)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569)⟩ ![
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38606035813188,38845998419295), powerIntervalFromScaled (306247603213/164463820800:ℚ) (38779755272396,39021601303365)⟩,⟨powerIntervalFromScaled (1708185426470656439/1000000000000000000:ℚ) (21812999190737,21837476426574), powerIntervalFromScaled (1759325492582448127/1000000000000000000:ℚ) (22770702118482,22797662610018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914), powerIntervalFromScaled (49539337079/27410636800:ℚ) (36335214047393,36550896502010)⟩,⟨powerIntervalFromScaled (1465311334589856439/1000000000000000000:ℚ) (17446045096333,17460012334394), powerIntervalFromScaled (1512255012446948127/1000000000000000000:ℚ) (18266090100133,18281921367012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907)⟩,⟨powerIntervalFromScaled (1972211179345056439/1000000000000000000:ℚ) (26892757855970,26931041457963), powerIntervalFromScaled (2026896981436648127/1000000000000000000:ℚ) (27985783108248,28027228296788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (306247603213/164463820800:ℚ) (38779755272396,39021601303365), powerIntervalFromScaled (767194176623/411159552000:ℚ) (38953896984090,39197634639516)⟩,⟨powerIntervalFromScaled (1716417420115586627/1000000000000000000:ℚ) (21966287531941,21991158226323), powerIntervalFromScaled (1767795263044012609/1000000000000000000:ℚ) (22930556706919,22957937413092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (36335214047393,36550896502010), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727)⟩,⟨powerIntervalFromScaled (1471963297615286627/1000000000000000000:ℚ) (17561526750522,17575753185636), powerIntervalFromScaled (1519117764765112609/1000000000000000000:ℚ) (18386959071015,18403069628244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783)⟩,⟨powerIntervalFromScaled (1981075833904686627/1000000000000000000:ℚ) (27069010400268,27107799548823), powerIntervalFromScaled (2036012038370712609/1000000000000000000:ℚ) (28169291974242,28211274066560)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713)⟩ ![
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (38953896984090,39197634639516), powerIntervalFromScaled (512512896809/274106368000:ℚ) (39128461104510,39374098595873)⟩,⟨powerIntervalFromScaled (1724647691593729703/1000000000000000000:ℚ) (22119879764791,22145146244499), powerIntervalFromScaled (1776263624541463867/1000000000000000000:ℚ) (23090734719926,23118538102501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36652169638425,36871202456872)⟩,⟨powerIntervalFromScaled (1478608551602729703/1000000000000000000:ℚ) (17677130117027,17691617118554), powerIntervalFromScaled (1525974010641363867/1000000000000000000:ℚ) (18507962683487,18524353989290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720)⟩,⟨powerIntervalFromScaled (1989938997099029703/1000000000000000000:ℚ) (27245593694431,27284890997904), powerIntervalFromScaled (2045125934326163867/1000000000000000000:ℚ) (28353152918599,28395674673862)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (512512896809/274106368000:ℚ) (39128461104510,39374098595873), powerIntervalFromScaled (192586128451/102789888000:ℚ) (39303447789633,39550993340281)⟩,⟨powerIntervalFromScaled (433219056106529879/250000000000000000:ℚ) (22273774498112,22299439084745), powerIntervalFromScaled (1784730559428670821/1000000000000000000:ℚ) (23251234740509,23279463256056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36652169638425,36871202456872), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020)⟩,⟨powerIntervalFromScaled (371311769454404879/250000000000000000:ℚ) (17792853566786,17807602496680), powerIntervalFromScaled (1532823730002570821/1000000000000000000:ℚ) (18629099265013,18645772770032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506)⟩,⟨powerIntervalFromScaled (499700163016579879/250000000000000000:ℚ) (27422506346731,27462314408007), powerIntervalFromScaled (2054238651251170821/1000000000000000000:ℚ) (28537364522701,28580428694594)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024)⟩ ![
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (39303447789633,39550993340281), powerIntervalFromScaled (1543839364789/822319104000:ℚ) (39478857195175,39728319040308)⟩,⟨powerIntervalFromScaled (217637875276700693/125000000000000000:ℚ) (22427970347089,22454035357063), powerIntervalFromScaled (1793196050144571391/1000000000000000000:ℚ) (23412055357980,23440711457871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36970615832919,37193027567514)⟩,⟨powerIntervalFromScaled (186484857201150693/125000000000000000:ℚ) (17908695477791,17923707690608), powerIntervalFromScaled (1539666902865171391/1000000000000000000:ℚ) (18750367150071,18767324297379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669)⟩,⟨powerIntervalFromScaled (250957597753250693/125000000000000000:ℚ) (27599746971230,27640068387723), powerIntervalFromScaled (2063350171180671391/1000000000000000000:ℚ) (28721925373682,28765534710409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (1543839364789/822319104000:ℚ) (39478857195175,39728319040308), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39654689476591,39906075863242)⟩,⟨powerIntervalFromScaled (1749328008636263511/1000000000000000000:ℚ) (22582465933193,22608933677745), powerIntervalFromScaled (180166007921253419/100000000000000000:ℚ) (23573195167890,23602281298299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36970615832919,37193027567514), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469)⟩,⟨powerIntervalFromScaled (1498503872410663511/1000000000000000000:ℚ) (18024654235032,18039931077939), powerIntervalFromScaled (154650350933523419/100000000000000000:ℚ) (18871764680104,18889006905207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474)⟩,⟨powerIntervalFromScaled (2016519370278063511/1000000000000000000:ℚ) (27777314187721,27818151551375), powerIntervalFromScaled (207246047623573419/100000000000000000:ℚ) (28906834064371,28950991308656)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676)⟩ ![
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39654689476591,39906075863242), powerIntervalFromScaled (1550140039151/822319104000:ℚ) (39830944789075,40084263976098)⟩,⟨powerIntervalFromScaled (439387806863377039/250000000000000000:ℚ) (22737259884135,22764132669319), powerIntervalFromScaled (1810122629240269141/1000000000000000000:ℚ) (23734652771972,23764171373875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469), powerIntervalFromScaled (50132622553/27410636800:ℚ) (37290553695976,37516372979769)⟩,⟨powerIntervalFromScaled (376280525934677039/250000000000000000:ℚ) (18140728230433,18156271043214), powerIntervalFromScaled (1553333529607369141/1000000000000000000:ℚ) (18993290203446,19010818934286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922)⟩,⟨powerIntervalFromScaled (506344100050877039/250000000000000000:ℚ) (27955206621697,27996562518990), powerIntervalFromScaled (2081569548622669141/1000000000000000000:ℚ) (29092089193234,29136797082320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (1550140039151/822319104000:ℚ) (39830944789075,40084263976098), powerIntervalFromScaled (388322594083/205579776000:ℚ) (40007623287565,40262883545613)⟩,⟨powerIntervalFromScaled (882886321251200849/500000000000000000:ℚ) (22892350833774,22919630960468), powerIntervalFromScaled (72743347316737013/40000000000000000:ℚ) (23896426778061,23926380287239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (37290553695976,37516372979769), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069)⟩,⟨powerIntervalFromScaled (755866766596250849/500000000000000000:ℚ) (18256915862783,18272725977845), powerIntervalFromScaled (62406277758561013/40000000000000000:ℚ) (19114942075255,19132758732221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755)⟩,⟨powerIntervalFromScaled (1017115927631000849/500000000000000000:ℚ) (28133422904259,28175299916200), powerIntervalFromScaled (83627094825305013/40000000000000000:ℚ) (29277689364327,29322950629976)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961)⟩ ![
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (40007623287565,40262883545613), powerIntervalFromScaled (30518445363/16123904000:ℚ) (40184725126737,40441934738252)⟩,⟨powerIntervalFromScaled (1773992237697589991/1000000000000000000:ℚ) (23047737422068,23075427185970), powerIntervalFromScaled (1827043223020288829/1000000000000000000:ℚ) (24058515800042,24088906647077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37611984289244,37841239835797)⟩,⟨powerIntervalFromScaled (1518338142452589991/1000000000000000000:ℚ) (18373215537660,18389294280040), powerIntervalFromScaled (1566973732774788829/1000000000000000000:ℚ) (19236718657448,19254824653381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456)⟩,⟨powerIntervalFromScaled (2043085718992189991/1000000000000000000:ℚ) (28311961672083,28354362374217), powerIntervalFromScaled (2099783924640688829/1000000000000000000:ℚ) (29463633187234,29509450555728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (30518445363/16123904000:ℚ) (40184725126737,40441934738252), powerIntervalFromScaled (779795525347/411159552000:ℚ) (40362250461012,40621417720204)⟩,⟨powerIntervalFromScaled (356441999406117951/200000000000000000:ℚ) (23203418295003,23231519986637), powerIntervalFromScaled (1835501232400818901/1000000000000000000:ℚ) (24220918457778,24251749068054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37611984289244,37841239835797), powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154)⟩,⟨powerIntervalFromScaled (304987182656257951/200000000000000000:ℚ) (18489625667383,18505974354759), powerIntervalFromScaled (1573783876495818901/1000000000000000000:ℚ) (19358618318643,19377015058841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247)⟩,⟨powerIntervalFromScaled (410387595002257951/200000000000000000:ℚ) (28490821567369,28533748529776), powerIntervalFromScaled (2108889193105118901/1000000000000000000:ℚ) (29649919277017,29696295469155)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (40362250461012,40621417720204), powerIntervalFromScaled (12501931103/6578552832:ℚ) (40540199444557,40801332657388)⟩,⟨powerIntervalFromScaled (1790425904568797041/1000000000000000000:ℚ) (23359392104527,23387908009241), powerIntervalFromScaled (1843957693996007491/1000000000000000000:ℚ) (24383633377045,24414906170752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154), powerIntervalFromScaled (151584438607/82231910400:ℚ) (37934908670941,38167629274115)⟩,⟨powerIntervalFromScaled (1531526827520897041/1000000000000000000:ℚ) (18606144670933,18622764613626), powerIntervalFromScaled (1580587355668707491/1000000000000000000:ℚ) (19480639434087,19499328316310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094)⟩,⟨powerIntervalFromScaled (2060788607013497041/1000000000000000000:ℚ) (28670001237770,28713457025067), powerIntervalFromScaled (2117993158566607491/1000000000000000000:ℚ) (29836546254158,29883483985260)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (12501931103/6578552832:ℚ) (40540199444557,40801332657388), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (899319972227737231/500000000000000000:ℚ) (23515657508499,23544589906467), powerIntervalFromScaled (1852412590822779251/1000000000000000000:ℚ) (24546659189490,24578376581616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (37934908670941,38167629274115), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (769055433546937231/500000000000000000:ℚ) (18722770973904,18739663474888), powerIntervalFromScaled (1587384150920579251/1000000000000000000:ℚ) (19602780385607,19621762800086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1034818799385137231/500000000000000000:ℚ) (28849499336359,28893486507700), powerIntervalFromScaled (2127095803648079251/1000000000000000000:ℚ) (30023512744519,30071014724424)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T3Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T3Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1370714200667,1383208960929)⟩,⟨powerIntervalFromScaled (193527326194810057/500000000000000000:ℚ) (2504246140690,2509229946008), powerIntervalFromScaled (659280804670297333/1000000000000000000:ℚ) (5445969642936,5450723973181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435), powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364)⟩,⟨powerIntervalFromScaled (213142438823060057/500000000000000000:ℚ) (2882952635539,2888106040339), powerIntervalFromScaled (684473309733297333/1000000000000000000:ℚ) (5752173605320,5756743056584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235)⟩,⟨powerIntervalFromScaled (206200371179510057/500000000000000000:ℚ) (2747011421704,2752112696559), powerIntervalFromScaled (678792703011597333/1000000000000000000:ℚ) (5682669235931,5687282750470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1370714200667,1383208960929), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1836902440929,1851170533831)⟩,⟨powerIntervalFromScaled (268901543074158537/500000000000000000:ℚ) (4046280554856,4051540888180), powerIntervalFromScaled (67075995718663311/100000000000000000:ℚ) (5584840381312,5589513845391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462)⟩,⟨powerIntervalFromScaled (292125987042608537/500000000000000000:ℚ) (4566001551692,4571144309803), powerIntervalFromScaled (70978593399403311/100000000000000000:ℚ) (6065089303002,6069445655462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405)⟩,⟨powerIntervalFromScaled (282411209895458537/500000000000000000:ℚ) (4346203515421,4351406959270), powerIntervalFromScaled (69598099217363311/100000000000000000:ℚ) (5893785711925,5898261672370)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1836902440929,1851170533831), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (566618410411195661/1000000000000000000:ℚ) (4366377387190,4371575914224), powerIntervalFromScaled (696864879439502759/1000000000000000000:ℚ) (5904707428969,5909175974693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (620462098947395661/1000000000000000000:ℚ) (4984602299489,4989588044192), powerIntervalFromScaled (743137990477002759/1000000000000000000:ℚ) (6485254383599,6489288355984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (594467370641395661/1000000000000000000:ℚ) (4682923063498,4688027302889), powerIntervalFromScaled (723789457144902759/1000000000000000000:ℚ) (6240425511566,6244652251479)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2677225231200,2693383654882)⟩,⟨powerIntervalFromScaled (76187224879986771/125000000000000000:ℚ) (4856635492953,4861674796701), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172)⟩,⟨powerIntervalFromScaled (83387423276361771/125000000000000000:ℚ) (5540436736760,5545136602543), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818)⟩,⟨powerIntervalFromScaled (79678973668286771/125000000000000000:ℚ) (5184709345292,5189601929461), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2677225231200,2693383654882), powerIntervalFromScaled (14820201653/25697472000:ℚ) (2995784214626,3012318513494)⟩,⟨powerIntervalFromScaled (305132551123499461/500000000000000000:ℚ) (4865556756302,4870592481638), powerIntervalFromScaled (337747479637265701/500000000000000000:ℚ) (5642442191591,5647080652236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172), powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518)⟩,⟨powerIntervalFromScaled (335831211022299461/500000000000000000:ℚ) (5595804621147,5600471487912), powerIntervalFromScaled (366491579076165701/500000000000000000:ℚ) (6356389591080,6360526711491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382)⟩,⟨powerIntervalFromScaled (319028947729099461/500000000000000000:ℚ) (5192139657747,5197028566574), powerIntervalFromScaled (351690928896265701/500000000000000000:ℚ) (5985430128612,5989842976565)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (2995784214626,3012318513494), powerIntervalFromScaled (60764020297/102789888000:ℚ) (3162383059975,3179051137041)⟩,⟨powerIntervalFromScaled (124756210621107449/200000000000000000:ℚ) (5023544377371,5028512881865), powerIntervalFromScaled (657761542512474511/1000000000000000000:ℚ) (5427672704170,5432437312820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844)⟩,⟨powerIntervalFromScaled (137417981305047449/200000000000000000:ℚ) (5784277908834,5788826599337), powerIntervalFromScaled (719071112378874511/1000000000000000000:ℚ) (6181172333189,6185443675230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2886267904352,2902691333364)⟩,⟨powerIntervalFromScaled (130283406694647449/200000000000000000:ℚ) (5351473526198,5356279984799), powerIntervalFromScaled (685522509562074511/1000000000000000000:ℚ) (5765040001544,5769601163342)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (60764020297/102789888000:ℚ) (3162383059975,3179051137041), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3333892303159,3350656209332)⟩,⟨powerIntervalFromScaled (620797780957845551/1000000000000000000:ℚ) (4988536602738,4993520625442), powerIntervalFromScaled (40913447901317401/62500000000000000:ℚ) (5389841576740,5394627156173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040)⟩,⟨powerIntervalFromScaled (686027021687045551/1000000000000000000:ℚ) (5771230079684,5775787238697), powerIntervalFromScaled (44865621765654901/62500000000000000:ℚ) (6165865884881,6170148616523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2886267904352,2902691333364), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246)⟩,⟨powerIntervalFromScaled (648218772166445551/1000000000000000000:ℚ) (5313190251315,5318017149473), powerIntervalFromScaled (42639167623961151/62500000000000000:ℚ) (5724653508859,5729240551813)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3333892303159,3350656209332), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3691731764920,3708568084262)⟩,⟨powerIntervalFromScaled (149644379879521751/250000000000000000:ℚ) (4730227783365,4735315242014), powerIntervalFromScaled (20708808913406779/31250000000000000:ℚ) (5487000010641,5491730971571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040), powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748)⟩,⟨powerIntervalFromScaled (166918343717371751/250000000000000000:ℚ) (5547391992142,5552087756069), powerIntervalFromScaled (11372676446508077/15625000000000000:ℚ) (6291576375382,6295763962579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249)⟩,⟨powerIntervalFromScaled (156347999754846751/250000000000000000:ℚ) (5042480309958,5047440274472), powerIntervalFromScaled (10782586705964327/15625000000000000:ℚ) (5821101822288,5825626385260)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3691731764920,3708568084262), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4069477958098,4086218905769)⟩,⟨powerIntervalFromScaled (117230383331418207/200000000000000000:ℚ) (4587677124171,4592813062740), powerIntervalFromScaled (649733766976257037/1000000000000000000:ℚ) (5331314006060,5336131277061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351)⟩,⟨powerIntervalFromScaled (131829543259778207/200000000000000000:ℚ) (5444366045279,5449121279886), powerIntervalFromScaled (718799908585257037/1000000000000000000:ℚ) (6177771950284,6182045827269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3809700283682,3826524962779)⟩,⟨powerIntervalFromScaled (122424262191218207/200000000000000000:ℚ) (4887159760125,4892186723091), powerIntervalFromScaled (676544399111957037/1000000000000000000:ℚ) (5655233879602,5659864452191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4069477958098,4086218905769), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4467299890443,4483767402103)⟩,⟨powerIntervalFromScaled (569362349269133409/1000000000000000000:ℚ) (4397255967703,4402446710013), powerIntervalFromScaled (632452252996716351/1000000000000000000:ℚ) (5125734026337,5130655238300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286)⟩,⟨powerIntervalFromScaled (646290172550833409/1000000000000000000:ℚ) (5290146676897,5294985687411), powerIntervalFromScaled (705450592367516351/1000000000000000000:ℚ) (6011126530172,6015521319091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3809700283682,3826524962779), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445)⟩,⟨powerIntervalFromScaled (594244435334933409/1000000000000000000:ℚ) (4680361523618,4685466652168), powerIntervalFromScaled (658430020438316351/1000000000000000000:ℚ) (5435721002605,5440481100966)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4467299890443,4483767402103), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (252225308686570491/500000000000000000:ℚ) (3685504461862,3690790677018), powerIntervalFromScaled (626800049293785881/1000000000000000000:ℚ) (5059049634154,5064002042275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286), powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941)⟩,⟨powerIntervalFromScaled (294667105572420491/500000000000000000:ℚ) (4624054684816,4629178848283), powerIntervalFromScaled (703764735493185881/1000000000000000000:ℚ) (5990183361733,5994592881100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063)⟩,⟨powerIntervalFromScaled (263208879316320491/500000000000000000:ℚ) (3921935982211,3927210671132), powerIntervalFromScaled (651701240002685881/1000000000000000000:ℚ) (5354879665467,5359684286438)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (297654092624762769/500000000000000000:ℚ) (4692588037799,4697688904194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (340151631647062769/500000000000000000:ℚ) (5701125569110,5705727501345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (308655278190212769/500000000000000000:ℚ) (4947712834923,4952714508422)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (987153071411/2500000000000:ℚ) (2578263421106,2583286481004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (434529073097/1000000000000:ℚ) (2964643216095,2969823489011)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18530981832868,18583491877227)⟩,⟨powerIntervalFromScaled (51805036956358207/200000000000000000:ℚ) (1393903839309,1397853387773), powerIntervalFromScaled (676499226060785881/1000000000000000000:ℚ) (5654683074863,5659313987964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913)⟩,⟨powerIntervalFromScaled (21366858206618207/200000000000000000:ℚ) (382970312491,384768547429), powerIntervalFromScaled (505409401829385881/1000000000000000000:ℚ) (3695727008721,3701013166240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983)⟩,⟨powerIntervalFromScaled (59686769685538207/200000000000000000:ℚ) (1713770658219,1718116789565), powerIntervalFromScaled (742977988136385881/1000000000000000000:ℚ) (6483217655446,6487253286870)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18530981832868,18583491877227), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (59569293476861771/125000000000000000:ℚ) (3392013643005,3397283684369), powerIntervalFromScaled (7589693034505601/7812500000000000:ℚ) (9586720011476,9587301028813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (38336266665411771/125000000000000000:ℚ) (1783368120590,1787788557509), powerIntervalFromScaled (6110479221299351/7812500000000000:ℚ) (6987688186063,6991285553931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (67817155160524271/125000000000000000:ℚ) (4098342498513,4103595182002), powerIntervalFromScaled (33424391186631779/31250000000000000:ℚ) (11029427597802,11030981708685)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24210952664206,24309353047739)⟩,⟨powerIntervalFromScaled (773237269479695661/1000000000000000000:ℚ) (6871951854823,6875654530305), powerIntervalFromScaled (1056110428306302759/1000000000000000000:ℚ) (10827682426061,10828920637242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391)⟩,⟨powerIntervalFromScaled (585414251421395661/1000000000000000000:ℚ) (4579257606831,4584396211838), powerIntervalFromScaled (857538016571502759/1000000000000000000:ℚ) (7991635508547,7994208568566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206)⟩,⟨powerIntervalFromScaled (870522392105495661/1000000000000000000:ℚ) (8168758731939,8171131609637), powerIntervalFromScaled (1171857977153002759/1000000000000000000:ℚ) (12598671250810,12602857002382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24210952664206,24309353047739), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26287775772121,26404583293992)⟩,⟨powerIntervalFromScaled (444317702976008537/500000000000000000:ℚ) (8417872323264,8419954360707), powerIntervalFromScaled (119290970665253311/100000000000000000:ℚ) (12929692580550,12934470680315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331)⟩,⟨powerIntervalFromScaled (345866037217658537/500000000000000000:ℚ) (5841372990718,5845884128953), powerIntervalFromScaled (98503516498643311/100000000000000000:ℚ) (9782456904644,9782765860299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474)⟩,⟨powerIntervalFromScaled (501687879315058537/500000000000000000:ℚ) (10049209884034,10049280820939), powerIntervalFromScaled (132754652040073311/100000000000000000:ℚ) (15109039222616,15118008584281)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26287775772121,26404583293992), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27360954265230,27487575125737)⟩,⟨powerIntervalFromScaled (1050892399164259881/1000000000000000000:ℚ) (10749844970496,10750962742898), powerIntervalFromScaled (1218195621383697333/1000000000000000000:ℚ) (13330831296817,13336343550838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779)⟩,⟨powerIntervalFromScaled (844844399156059881/1000000000000000000:ℚ) (7819663650127,7822425683784), powerIntervalFromScaled (1005644775887897333/1000000000000000000:ℚ) (10082328848972,10082447722910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716)⟩,⟨powerIntervalFromScaled (1184306277152759881/1000000000000000000:ℚ) (12794085564662,12798619507368), powerIntervalFromScaled (1362746384281597333/1000000000000000000:ℚ) (15696100409573,15706279183977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27360954265230,27487575125737), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28457413498969,28594261835729)⟩,⟨powerIntervalFromScaled (1110158967713974001/1000000000000000000:ℚ) (11644182244943,11646731337400), powerIntervalFromScaled (1283433300136860869/1000000000000000000:ℚ) (14383309642946,14390829502436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845)⟩,⟨powerIntervalFromScaled (899515130634074001/1000000000000000000:ℚ) (8568631028648,8570531899102), powerIntervalFromScaled (1066189663348460869/1000000000000000000:ℚ) (10978531956615,10980005868171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501)⟩,⟨powerIntervalFromScaled (1253369951002174001/1000000000000000000:ℚ) (13895185121451,13901759571073), powerIntervalFromScaled (1438212830614060869/1000000000000000000:ℚ) (16978078146622,16991006393543)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28457413498969,28594261835729), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29577229128405,29724724709964)⟩,⟨powerIntervalFromScaled (292276389871279767/250000000000000000:ℚ) (12555591060114,12559700636021), powerIntervalFromScaled (337099853956280251/250000000000000000:ℚ) (15455976011039,15465656209339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986)⟩,⟨powerIntervalFromScaled (238462633951529767/250000000000000000:ℚ) (9333996515367,9334920308269), powerIntervalFromScaled (281611685906830251/250000000000000000:ℚ) (11893860464622,11896827154780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109)⟩,⟨powerIntervalFromScaled (330605586754054767/250000000000000000:ℚ) (15024165290159,15032962491758), powerIntervalFromScaled (378430988609905251/250000000000000000:ℚ) (18291940547522,18307831450043)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29577229128405,29724724709964), powerIntervalFromScaled (170521832987/102789888000:ℚ) (30145918931905,30298897290202)⟩,⟨powerIntervalFromScaled (627368879076836927/500000000000000000:ℚ) (13917278628980,13923895342399), powerIntervalFromScaled (1355063796349842107/1000000000000000000:ℚ) (15567373033549,15577283864754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27923918088493,28055765214531)⟩,⟨powerIntervalFromScaled (517428213837636927/500000000000000000:ℚ) (10511741403357,10512495819943), powerIntervalFromScaled (1130750588782742107/1000000000000000000:ℚ) (11960111671627,11963190443805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458)⟩,⟨powerIntervalFromScaled (709235185187386927/500000000000000000:ℚ) (16639665515331,16651853964148), powerIntervalFromScaled (1525779866675442107/1000000000000000000:ℚ) (18504532879287,18520916211634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (30145918931905,30298897290202), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30720475708366,30879043866623)⟩,⟨powerIntervalFromScaled (642293720836510057/500000000000000000:ℚ) (14402153955877,14409710797209), powerIntervalFromScaled (1386692633274406491/1000000000000000000:ℚ) (16099461645588,16110489802765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27923918088493,28055765214531), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012)⟩,⟨powerIntervalFromScaled (531193678665910057/500000000000000000:ℚ) (10921548412605,10922932935059), powerIntervalFromScaled (1160014917013306491/1000000000000000000:ℚ) (12413635694723,12417495771748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643)⟩,⟨powerIntervalFromScaled (726822315153810057/500000000000000000:ℚ) (17244082697544,17257599286177), powerIntervalFromScaled (1562879817276406491/1000000000000000000:ℚ) (19163554990003,19181487016677)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30720475708366,30879043866623), powerIntervalFromScaled (57829420119/34263296000:ℚ) (31300908610955,31465174277573)⟩,⟨powerIntervalFromScaled (1314351346176475209/1000000000000000000:ℚ) (14890786158887,14899314208885), powerIntervalFromScaled (1418243236918801391/1000000000000000000:ℚ) (16635784582530,16647964604450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422)⟩,⟨powerIntervalFromScaled (1089828810556175209/1000000000000000000:ℚ) (11334878314921,11336920795782), powerIntervalFromScaled (1189197066903701391/1000000000000000000:ℚ) (12871119086915,12875791473935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711)⟩,⟨powerIntervalFromScaled (1488811101106575209/1000000000000000000:ℚ) (17855079549298,17869969770349), powerIntervalFromScaled (1599981287332601391/1000000000000000000:ℚ) (19829787287787,19849318159970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (31300908610955,31465174277573), powerIntervalFromScaled (87485737021/51394944000:ℚ) (31887226728344,32057298292917)⟩,⟨powerIntervalFromScaled (672013943160417077/500000000000000000:ℚ) (15383040993013,15392570815122), powerIntervalFromScaled (144971387211948169/100000000000000000:ℚ) (17176203545127,17189569434841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823)⟩,⟨powerIntervalFromScaled (558589614315467077/500000000000000000:ℚ) (11751593426073,11754321232823), powerIntervalFromScaled (121829533111008169/100000000000000000:ℚ) (13332420693881,13337935891716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502)⟩,⟨powerIntervalFromScaled (761984178017567077/500000000000000000:ℚ) (18472539807512,18488848807957), powerIntervalFromScaled (163708271097798169/100000000000000000:ℚ) (20503111074220,20524290595049)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (31887226728344,32057298292917), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32479439085707,32655425615093)⟩,⟨powerIntervalFromScaled (343403877955576909/250000000000000000:ℚ) (15878787125643,15889348766934), powerIntervalFromScaled (1481102842364235531/1000000000000000000:ℚ) (17720583077726,17735168303015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502)⟩,⟨powerIntervalFromScaled (286109271868976909/250000000000000000:ℚ) (12171559497604,12174999513319), powerIntervalFromScaled (1247308040505135531/1000000000000000000:ℚ) (13797402674028,13803790679418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982)⟩,⟨powerIntervalFromScaled (389778750507751909/250000000000000000:ℚ) (19096349970820,19114122551501), powerIntervalFromScaled (1674182559553135531/1000000000000000000:ℚ) (21183410340413,21206287963987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32479439085707,32655425615093), powerIntervalFromScaled (14828158451/8565824000:ℚ) (33077554645701,33259565880148)⟩,⟨powerIntervalFromScaled (87694544128566933/62500000000000000:ℚ) (16377895992213,16389518984421), powerIntervalFromScaled (1512408488231990491/1000000000000000000:ℚ) (18268790431476,18284627925413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113)⟩,⟨powerIntervalFromScaled (73225056016248183/62500000000000000:ℚ) (12594645523282,12598824147445), powerIntervalFromScaled (1276233562628490491/1000000000000000000:ℚ) (14265930318599,14273220624615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532)⟩,⟨powerIntervalFromScaled (99640604895848183/62500000000000000:ℚ) (19726399152864,19745679768081), powerIntervalFromScaled (1711279340070390491/1000000000000000000:ℚ) (21870571627993,21895196458503)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (33077554645701,33259565880148), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33378828910655,33563893859612)⟩,⟨powerIntervalFromScaled (180975818773720447/125000000000000000:ℚ) (17143296798238,17156589770526), powerIntervalFromScaled (756522853004839859/500000000000000000:ℚ) (18280003304666,18295866662038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113), powerIntervalFromScaled (69117757721/41115955200:ℚ) (31028642732872,31190229582118)⟩,⟨powerIntervalFromScaled (151744720192257947/125000000000000000:ℚ) (13263333738269,13268721228601), powerIntervalFromScaled (637839639130139859/500000000000000000:ℚ) (14256906173565,14264178888923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732)⟩,⟨powerIntervalFromScaled (205582452579520447/125000000000000000:ℚ) (20641482401960,20663004711374), powerIntervalFromScaled (857421136460839859/500000000000000000:ℚ) (21936930614952,21961725836654)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33378828910655,33563893859612), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33681582309416,33869728658739)⟩,⟨powerIntervalFromScaled (731322705618797933/500000000000000000:ℚ) (17399830324265,17413694142131), powerIntervalFromScaled (1528472900654310239/1000000000000000000:ℚ) (18552126589898,18568620647757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (31028642732872,31190229582118), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780)⟩,⟨powerIntervalFromScaled (613813396729647933/500000000000000000:ℚ) (13481428993116,13487221385686), powerIntervalFromScaled (1289914014958410239/1000000000000000000:ℚ) (14489224025944,14496952202293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220)⟩,⟨powerIntervalFromScaled (831193029869347933/500000000000000000:ℚ) (20966343897540,20988676228537), powerIntervalFromScaled (1733215308502410239/1000000000000000000:ℚ) (22280123414973,22305804458479)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33681582309416,33869728658739), powerIntervalFromScaled (120108481293/68526592000:ℚ) (33985815945154,34177071463805)⟩,⟨powerIntervalFromScaled (144283304719417/97656250000000:ℚ) (17657150594442,17671592484661), powerIntervalFromScaled (385969536634528127/250000000000000000:ℚ) (18825117103324,18842249652377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31612206545291,31779548501929)⟩,⟨powerIntervalFromScaled (7757948152595813/6250000000000000:ℚ) (13700248143870,13706451891085), powerIntervalFromScaled (326031462587628127/250000000000000000:ℚ) (14722338913903,14730529508583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440)⟩,⟨powerIntervalFromScaled (10500681114153313/6250000000000000:ℚ) (21292726053795,21315879505455), powerIntervalFromScaled (437896635400403127/250000000000000000:ℚ) (22624947554547,22651526306506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (33985815945154,34177071463805), powerIntervalFromScaled (90452164391/51394944000:ℚ) (34291530917306,34485923457122)⟩,⟨powerIntervalFromScaled (37306331456616059/25000000000000000:ℚ) (17915242419026,17930269543894), powerIntervalFromScaled (779630625246717961/500000000000000000:ℚ) (19098959243052,19116738007959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31612206545291,31779548501929), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181)⟩,⟨powerIntervalFromScaled (31372307956958559/25000000000000000:ℚ) (13919775853530,13926397347198), powerIntervalFromScaled (659157297249667961/500000000000000000:ℚ) (14956235115125,14964895023292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027)⟩,⟨powerIntervalFromScaled (42445705399303559/25000000000000000:ℚ) (21620615849041,21644601476728), powerIntervalFromScaled (884977899691967961/500000000000000000:ℚ) (22971389765829,22998878069180)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (34291530917306,34485923457122), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34598728321604,34796285817066)⟩,⟨powerIntervalFromScaled (150702188769495571/100000000000000000:ℚ) (18174090752508,18189710209928), powerIntervalFromScaled (787311010664717129/500000000000000000:ℚ) (19373637549887,19392070189323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32201660383436,32374866197976)⟩,⟨powerIntervalFromScaled (126848846073405571/100000000000000000:ℚ) (14139996949582,14147042520991), powerIntervalFromScaled (666240029710217129/500000000000000000:ℚ) (15190897069307,15200033123991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852)⟩,⟨powerIntervalFromScaled (171554361437845571/100000000000000000:ℚ) (21950000395861,21974829211219), powerIntervalFromScaled (894161455454017129/500000000000000000:ℚ) (23319436913513,23347846567448)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34598728321604,34796285817066), powerIntervalFromScaled (60795847489/34263296000:ℚ) (34907409250102,35108159718106)⟩,⟨powerIntervalFromScaled (1521766753064590071/1000000000000000000:ℚ) (18433680690459,18449899514028), powerIntervalFromScaled (198745033724394777/125000000000000000:ℚ) (19649136704252,19668230810969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32201660383436,32374866197976), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603)⟩,⟨powerIntervalFromScaled (1282059959247790071/1000000000000000000:ℚ) (14360896419952,14368372339954), powerIntervalFromScaled (168327757380607277/125000000000000000:ℚ) (15426309374237,15435928346397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053)⟩,⟨powerIntervalFromScaled (1733255016724490071/1000000000000000000:ℚ) (22280866937888,22306549908833), powerIntervalFromScaled (225835963386232277/125000000000000000:ℚ) (23669075991692,23698418751634)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (34907409250102,35108159718106), powerIntervalFromScaled (366258298619/205579776000:ℚ) (35217574791204,35421546330836)⟩,⟨powerIntervalFromScaled (768243840294768967/500000000000000000:ℚ) (18693997466475,18710822625573), powerIntervalFromScaled (1605275808543962883/1000000000000000000:ℚ) (19925441523226,19945204624118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238)⟩,⟨powerIntervalFromScaled (647803321515668967/500000000000000000:ℚ) (14582459409119,14590371888210), powerIntervalFromScaled (1360740409184162883/1000000000000000000:ℚ) (15662456782036,15672565380622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073)⟩,⟨powerIntervalFromScaled (875481133971668967/500000000000000000:ℚ) (22613202846727,22639750897444), powerIntervalFromScaled (1825050020667662883/1000000000000000000:ℚ) (24020294120857,24050581698425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (35217574791204,35421546330836), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35529226029693,35736446821998)⟩,⟨powerIntervalFromScaled (1551184498222693181/1000000000000000000:ℚ) (18955026449240,18972464849119), powerIntervalFromScaled (810284226049015059/500000000000000000:ℚ) (20202536957656,20222976513825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238), powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972)⟩,⟨powerIntervalFromScaled (1309128343011193181/1000000000000000000:ℚ) (14804671214379,14813026402786), powerIntervalFromScaled (687417463747715059/500000000000000000:ℚ) (15899324195527,15909929067544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695)⟩,⟨powerIntervalFromScaled (1768665214628093181/1000000000000000000:ℚ) (22946995618970,22974419629912), powerIntervalFromScaled (921704843083865059/500000000000000000:ℚ) (24373078544989,24404322607976)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35529226029693,35736446821998), powerIntervalFromScaled (123074908663/68526592000:ℚ) (35842364046753,36052862354515)⟩,⟨powerIntervalFromScaled (1565857035622018233/1000000000000000000:ℚ) (19216753139674,19234811621554), powerIntervalFromScaled (408959504203557311/250000000000000000:ℚ) (20480408089391,20501531496216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840)⟩,⟨powerIntervalFromScaled (1322624891795918233/1000000000000000000:ℚ) (15027517282224,15036321269996), powerIntervalFromScaled (347226358361682311/250000000000000000:ℚ) (16136896664738,16148004395313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078)⟩,⟨powerIntervalFromScaled (1786363705000518233/1000000000000000000:ℚ) (23282232873310,23310543681200), powerIntervalFromScaled (465441634967632311/250000000000000000:ℚ) (24727416628741,24759628801090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (35842364046753,36052862354515), powerIntervalFromScaled (185353969837/102789888000:ℚ) (36156989920001,36370794087515)⟩,⟨powerIntervalFromScaled (1580505124119928271/1000000000000000000:ℚ) (19479163168200,19497848509361), powerIntervalFromScaled (66043372834030771/40000000000000000:ℚ) (20759040128591,20780854715802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856)⟩,⟨powerIntervalFromScaled (1336096123647128271/1000000000000000000:ℚ) (15250983204908,15260242022004), powerIntervalFromScaled (56118069931394771/40000000000000000:ℚ) (16375159383552,16386776496004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791)⟩,⟨powerIntervalFromScaled (1804057588881628271/1000000000000000000:ℚ) (23618902347782,23648110745614), powerIntervalFromScaled (75204816791134771/40000000000000000:ℚ) (25083295854728,25116487716510)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (36156989920001,36370794087515), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36473104723507,36690243176363)⟩,⟨powerIntervalFromScaled (31902571933866743/20000000000000000:ℚ) (19742242292085,19761561205964), powerIntervalFromScaled (833153592067720263/500000000000000000:ℚ) (21038418411151,21060931442900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042)⟩,⟨powerIntervalFromScaled (26990837488974743/20000000000000000:ℚ) (15475054717095,15484774333478), powerIntervalFromScaled (708486847501670263/500000000000000000:ℚ) (16614097686474,16626230642387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849)⟩,⟨powerIntervalFromScaled (36434934353232743/20000000000000000:ℚ) (23956991897061,23987108634100), powerIntervalFromScaled (949235582792020263/500000000000000000:ℚ) (25440703820916,25474886908312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36473104723507,36690243176363), powerIntervalFromScaled (31139530587/17131648000:ℚ) (36790709527826,37011210772683)⟩,⟨powerIntervalFromScaled (1609727287933856541/1000000000000000000:ℚ) (20005976392868,20025935529160), powerIntervalFromScaled (420376607083355017/250000000000000000:ℚ) (21318528396182,21341747071120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454)⟩,⟨powerIntervalFromScaled (1362961981678156541/1000000000000000000:ℚ) (15699717692649,15709904018382), powerIntervalFromScaled (357742774577630017/250000000000000000:ℚ) (16853697045502,16866352244796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744)⟩,⟨powerIntervalFromScaled (1839430944271756541/1000000000000000000:ℚ) (24296489489876,24327525271669), powerIntervalFromScaled (479204654659880017/250000000000000000:ℚ) (25799628238074,25834814043355)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (36790709527826,37011210772683), powerIntervalFromScaled (748831947773/411159552000:ℚ) (36950071013882,37172264370013)⟩,⟨powerIntervalFromScaled (1632916161202463287/1000000000000000000:ℚ) (20427144990494,20448136891648), powerIntervalFromScaled (1680538511379053797/1000000000000000000:ℚ) (21300655856476,21323829348332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34464723086771,34660898408562)⟩,⟨powerIntervalFromScaled (1384971411560663287/1000000000000000000:ℚ) (16070361751352,16081328139248), powerIntervalFromScaled (1429401915233953797/1000000000000000000:ℚ) (16826783201027,16839379491459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432)⟩,⟨powerIntervalFromScaled (1865725250338663287/1000000000000000000:ℚ) (24804040578338,24836463066227), powerIntervalFromScaled (1917432434620953797/1000000000000000000:ℚ) (25811663316852,25846882869553)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (748831947773/411159552000:ℚ) (36950071013882,37172264370013), powerIntervalFromScaled (375157580729/205579776000:ℚ) (37109805400018,37333698024390)⟩,⟨powerIntervalFromScaled (1640237182625922763/1000000000000000000:ℚ) (20560683335657,20582005317777), powerIntervalFromScaled (211009904686866801/125000000000000000:ℚ) (21440019202975,21463545587070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34464723086771,34660898408562), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217)⟩,⟨powerIntervalFromScaled (1391702389914822763/1000000000000000000:ℚ) (16184253118415,16195461691046), powerIntervalFromScaled (179542643159704301/125000000000000000:ℚ) (16945903359127,16958760848042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482)⟩,⟨powerIntervalFromScaled (1874606455385122763/1000000000000000000:ℚ) (24976213376967,25009109684038), powerIntervalFromScaled (240819997825516801/125000000000000000:ℚ) (25990834414961,26026557334072)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (37109805400018,37333698024390), powerIntervalFromScaled (250599458381/137053184000:ℚ) (37269912819074,37495511878728)⟩,⟨powerIntervalFromScaled (1647551940477127341/1000000000000000000:ℚ) (20694379521285,20716033227009), powerIntervalFromScaled (211951741867044447/125000000000000000:ℚ) (21579555346780,21603436369049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34772757620725,34972113700076)⟩,⟨powerIntervalFromScaled (1398426890917627341/1000000000000000000:ℚ) (16298286324627,16309738540731), powerIntervalFromScaled (180409264633894447/125000000000000000:ℚ) (17065178803710,17078299040714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200)⟩,⟨powerIntervalFromScaled (1883486378033227341/1000000000000000000:ℚ) (25148734100507,25182106900845), powerIntervalFromScaled (241960824160444447/125000000000000000:ℚ) (26170375085438,26206604195865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (250599458381/137053184000:ℚ) (37269912819074,37495511878728), powerIntervalFromScaled (188320397207/102789888000:ℚ) (37430393403676,37657706075712)⟩,⟨powerIntervalFromScaled (1654860414595498077/1000000000000000000:ℚ) (20828231823144,20850218887147), powerIntervalFromScaled (85157129105738557/50000000000000000:ℚ) (21719262519058,21743499917309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34772757620725,34972113700076), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550)⟩,⟨powerIntervalFromScaled (1405144894760598077/1000000000000000000:ℚ) (16412459650280,16424156961111), powerIntervalFromScaled (72510040469928557/50000000000000000:ℚ) (17184607772186,17197992299237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614)⟩,⟨powerIntervalFromScaled (1892365000385198077/1000000000000000000:ℚ) (25321601282847,25355453245053), powerIntervalFromScaled (97240612375248557/50000000000000000:ℚ) (26350283835879,26387021957054)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (37430393403676,37657706075712), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37591247286236,37820280757800)⟩,⟨powerIntervalFromScaled (831081292458111509/500000000000000000:ℚ) (20962238524217,20984560573217), powerIntervalFromScaled (855332578771208497/500000000000000000:ℚ) (21859138958135,21883734462056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550), powerIntervalFromScaled (8602639373/4837171200:ℚ) (35082276293593,35284841193814)⟩,⟨powerIntervalFromScaled (705928190864911509/500000000000000000:ℚ) (16526771383676,16538715233008), powerIntervalFromScaled (728560600571908497/500000000000000000:ℚ) (17304188509901,17317838861320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478)⟩,⟨powerIntervalFromScaled (950621152317311509/500000000000000000:ℚ) (25494813464450,25529147251644), powerIntervalFromScaled (976968463105108497/500000000000000000:ℚ) (26530559180381,26567809126258)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37591247286236,37820280757800), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37752474598951,37983236067221)⟩,⟨powerIntervalFromScaled (1669458431467889053/1000000000000000000:ℚ) (21096397914607,21119056567373), powerIntervalFromScaled (1718181639831660011/1000000000000000000:ℚ) (21999182909429,22024138240593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (35082276293593,35284841193814), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797)⟩,⟨powerIntervalFromScaled (1418561332203589053/1000000000000000000:ℚ) (16641219821008,16653411645147), powerIntervalFromScaled (1464035271289260011/1000000000000000000:ℚ) (17423919270049,17437836972520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270)⟩,⟨powerIntervalFromScaled (1910118273063889053/1000000000000000000:ℚ) (25668369192252,25703187462076), powerIntervalFromScaled (1963060610436560011/1000000000000000000:ℚ) (26711199639476,26748964218534)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37752474598951,37983236067221), powerIntervalFromScaled (757731229883/411159552000:ℚ) (37914075473808,38146572145980)⟩,⟨powerIntervalFromScaled (1676747934373058527/1000000000000000000:ℚ) (21230708291499,21253705158856), powerIntervalFromScaled (86284600384735433/50000000000000000:ℚ) (22139392625395,22164709497267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797), powerIntervalFromScaled (9789210321/5482127360:ℚ) (35393280191734,35599082058193)⟩,⟨powerIntervalFromScaled (1425259726652758527/1000000000000000000:ℚ) (16755803266308,16768244494091), powerIntervalFromScaled (73547149945800433/50000000000000000:ℚ) (17543798313606,17557984886186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196)⟩,⟨powerIntervalFromScaled (1918992888045058527/1000000000000000000:ℚ) (25842267019628,25877572424242), powerIntervalFromScaled (98609164065815433/50000000000000000:ℚ) (26892203740075,26930485755314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (37914075473808,38146572145980), powerIntervalFromScaled (47450902723/25697472000:ℚ) (38076050042577,38310289135855)⟩,⟨powerIntervalFromScaled (168403107384662663/100000000000000000:ℚ) (21365167959074,21388504643910), powerIntervalFromScaled (1733196239941847009/1000000000000000000:ℚ) (22279766365445,22305446483382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (35393280191734,35599082058193), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454)⟩,⟨powerIntervalFromScaled (143195154563922663/100000000000000000:ℚ) (16870520031340,16883212084149), powerIntervalFromScaled (1477844363201747009/1000000000000000000:ℚ) (17663823909231,17678280863352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190)⟩,⟨powerIntervalFromScaled (192786613203782663/100000000000000000:ℚ) (26016505506297,26052300692385), powerIntervalFromScaled (1981304920075347009/1000000000000000000:ℚ) (27073570015388,27112372264331)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388)⟩ ![
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (38076050042577,38310289135855), powerIntervalFromScaled (253565885751/137053184000:ℚ) (38238398436822,38474387178400)⟩,⟨powerIntervalFromScaled (422826957548752157/250000000000000000:ℚ) (21499775228442,21523453325717), powerIntervalFromScaled (870347157740698209/500000000000000000:ℚ) (22420302395895,22446347457158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35705770397895,35914837457796)⟩,⟨powerIntervalFromScaled (359659192453827157/250000000000000000:ℚ) (16985368435534,16998312727297), powerIntervalFromScaled (742369671710498209/500000000000000000:ℚ) (17783994333200,17798723172678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914)⟩,⟨powerIntervalFromScaled (484184496897377157/250000000000000000:ℚ) (26191083218273,26227370827038), powerIntervalFromScaled (995212754016398209/500000000000000000:ℚ) (27255297004868,27294622279559)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (253565885751/137053184000:ℚ) (38238398436822,38474387178400), powerIntervalFromScaled (381090435469/205579776000:ℚ) (38401120787892,38638866414945)⟩,⟨powerIntervalFromScaled (424644545953999851/250000000000000000:ℚ) (21634528417593,21658549514342), powerIntervalFromScaled (874093106659124771/500000000000000000:ℚ) (22560998989890,22587410683644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35705770397895,35914837457796), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197)⟩,⟨powerIntervalFromScaled (361328844980824851/250000000000000000:ℚ) (17100346805905,17113544743106), powerIntervalFromScaled (745813959471724771/500000000000000000:ℚ) (17904307869320,17919310090356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759)⟩,⟨powerIntervalFromScaled (486402109333474851/250000000000000000:ℚ) (26365998727791,26402781394961), powerIntervalFromScaled (999772513299824771/500000000000000000:ℚ) (27437383254136,27477234341140)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324)⟩ ![
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (38401120787892,38638866414945), powerIntervalFromScaled (763664084623/411159552000:ℚ) (38564217226930,38803726986598)⟩,⟨powerIntervalFromScaled (426460528799299211/250000000000000000:ℚ) (21769425851316,21793791526658), powerIntervalFromScaled (219458989069216503/125000000000000000:ℚ) (22701854427355,22728634434680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197), powerIntervalFromScaled (148024725763/82231910400:ℚ) (36019747991243,36232108553401)⟩,⟨powerIntervalFromScaled (362996839198549211/250000000000000000:ℚ) (17215453476970,17228906458653), powerIntervalFromScaled (187313758654254003/125000000000000000:ℚ) (18024762808864,18040039900053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848)⟩,⟨powerIntervalFromScaled (488619365997674211/250000000000000000:ℚ) (26541250613245,26578530969072), powerIntervalFromScaled (251082932159841503/125000000000000000:ℚ) (27619827314932,27660206995335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (763664084623/411159552000:ℚ) (38564217226930,38803726986598), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38727687884867,38968969034242)⟩,⟨powerIntervalFromScaled (856549802458056227/500000000000000000:ℚ) (21904465861154,21929177686298), powerIntervalFromScaled (440787848096015509/250000000000000000:ℚ) (22842866994919,22870016988810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (36019747991243,36232108553401), powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914)⟩,⟨powerIntervalFromScaled (729326340673706227/500000000000000000:ℚ) (17330686790678,17344396208456), powerIntervalFromScaled (376346443462815509/250000000000000000:ℚ) (18145357450482,18160910892816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41066671681417,41333642433848), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035)⟩,⟨powerIntervalFromScaled (981672525182406227/500000000000000000:ℚ) (26716837459132,26754618128391), powerIntervalFromScaled (504445195415840509/250000000000000000:ℚ) (27802627745045,27843538794453)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569)⟩ ![
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38727687884867,38968969034242), powerIntervalFromScaled (766630511993/411159552000:ℚ) (38891532892427,39134592698542)⟩,⟨powerIntervalFromScaled (1720350633638556439/1000000000000000000:ℚ) (22039646785325,22064706323577), powerIntervalFromScaled (1770624632100148127/1000000000000000000:ℚ) (22984034985867,23011556631243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914), powerIntervalFromScaled (49539337079/27410636800:ℚ) (36335214047393,36550896502010)⟩,⟨powerIntervalFromScaled (1465311334589856439/1000000000000000000:ℚ) (17446045096333,17460012334394), powerIntervalFromScaled (1512255012446948127/1000000000000000000:ℚ) (18266090100133,18281921367012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907)⟩,⟨powerIntervalFromScaled (1972211179345056439/1000000000000000000:ℚ) (26892757855970,26931041457963), powerIntervalFromScaled (2026896981436648127/1000000000000000000:ℚ) (27985783108248,28027228296788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (766630511993/411159552000:ℚ) (38891532892427,39134592698542), powerIntervalFromScaled (22591580167/12092928000:ℚ) (39055752380126,39300598119941)⟩,⟨powerIntervalFromScaled (1727595182118686627/1000000000000000000:ℚ) (22174966968677,22200375775447), powerIntervalFromScaled (1778091611086512609/1000000000000000000:ℚ) (23125356700071,23153251653780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (36335214047393,36550896502010), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727)⟩,⟨powerIntervalFromScaled (1471963297615286627/1000000000000000000:ℚ) (17561526750522,17575753185636), powerIntervalFromScaled (1519117764765112609/1000000000000000000:ℚ) (18386959071015,18403069628244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41426339410287,41697316191907), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783)⟩,⟨powerIntervalFromScaled (1981075833904686627/1000000000000000000:ℚ) (27069010400268,27107799548823), powerIntervalFromScaled (2036012038370712609/1000000000000000000:ℚ) (28169291974242,28211274066560)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713)⟩ ![
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (39055752380126,39300598119941), powerIntervalFromScaled (256532313121/137053184000:ℚ) (39220346478272,39466985438660)⟩,⟨powerIntervalFromScaled (1734833231197329703/1000000000000000000:ℚ) (22310424762609,22336184385418), powerIntervalFromScaled (1785552308820163867/1000000000000000000:ℚ) (23266830443928,23295100354752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36652169638425,36871202456872)⟩,⟨powerIntervalFromScaled (1478608551602729703/1000000000000000000:ℚ) (17677130117027,17691617118554), powerIntervalFromScaled (1525974010641363867/1000000000000000000:ℚ) (18507962683487,18524353989290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720)⟩,⟨powerIntervalFromScaled (1989938997099029703/1000000000000000000:ℚ) (27245593694431,27284890997904), powerIntervalFromScaled (2045125934326163867/1000000000000000000:ℚ) (28353152918599,28395674673862)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (256532313121/137053184000:ℚ) (39220346478272,39466985438660), powerIntervalFromScaled (96385019131/51394944000:ℚ) (39385315316970,39633754794703)⟩,⟨powerIntervalFromScaled (435516190450579879/250000000000000000:ℚ) (22446018525035,22472130503522), powerIntervalFromScaled (1793006704870870821/1000000000000000000:ℚ) (23408454530321,23437101038981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36652169638425,36871202456872), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020)⟩,⟨powerIntervalFromScaled (371311769454404879/250000000000000000:ℚ) (17792853566786,17807602496680), powerIntervalFromScaled (1532823730002570821/1000000000000000000:ℚ) (18629099265013,18645772770032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41787705380912,42062721693720), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506)⟩,⟨powerIntervalFromScaled (499700163016579879/250000000000000000:ℚ) (27422506346731,27462314408007), powerIntervalFromScaled (2054238651251170821/1000000000000000000:ℚ) (28537364522701,28580428694594)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024)⟩ ![
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (39385315316970,39633754794703), powerIntervalFromScaled (772563366733/411159552000:ℚ) (39550659026117,39800906327857)⟩,⟨powerIntervalFromScaled (218661219368413193/125000000000000000:ℚ) (22581746620314,22608212486243), powerIntervalFromScaled (1800454778899471391/1000000000000000000:ℚ) (23550227278542,23579252017708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36970615832919,37193027567514)⟩,⟨powerIntervalFromScaled (186484857201150693/125000000000000000:ℚ) (17908695477791,17923707690608), powerIntervalFromScaled (1539666902865171391/1000000000000000000:ℚ) (18750367150071,18767324297379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669)⟩,⟨powerIntervalFromScaled (250957597753250693/125000000000000000:ℚ) (27599746971230,27640068387723), powerIntervalFromScaled (2063350171180671391/1000000000000000000:ℚ) (28721925373682,28765534710409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (772563366733/411159552000:ℚ) (39550659026117,39800906327857), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39716377735404,39968440177688)⟩,⟨powerIntervalFromScaled (1756508191730463511/1000000000000000000:ℚ) (22717607419187,22744428696451), powerIntervalFromScaled (180789651065713419/100000000000000000:ℚ) (23692147014239,23721551608531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36970615832919,37193027567514), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469)⟩,⟨powerIntervalFromScaled (1498503872410663511/1000000000000000000:ℚ) (18024654235032,18039931077939), powerIntervalFromScaled (154650350933523419/100000000000000000:ℚ) (18871764680104,18889006905207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42150770811593,42429860250669), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474)⟩,⟨powerIntervalFromScaled (2016519370278063511/1000000000000000000:ℚ) (27777314187721,27818151551375), powerIntervalFromScaled (207246047623573419/100000000000000000:ℚ) (28906834064371,28950991308656)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676)⟩ ![
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39716377735404,39968440177688), powerIntervalFromScaled (775529794103/411159552000:ℚ) (39882471574322,40136356483547)⟩,⟨powerIntervalFromScaled (440930013333702039/250000000000000000:ℚ) (22853599298731,22880777503365), powerIntervalFromScaled (1815331879985169141/1000000000000000000:ℚ) (23834212069371,23863998135367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469), powerIntervalFromScaled (50132622553/27410636800:ℚ) (37290553695976,37516372979769)⟩,⟨powerIntervalFromScaled (376280525934677039/250000000000000000:ℚ) (18140728230433,18156271043214), powerIntervalFromScaled (1553333529607369141/1000000000000000000:ℚ) (18993290203446,19010818934286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922)⟩,⟨powerIntervalFromScaled (506344100050877039/250000000000000000:ℚ) (27955206621697,27996562518990), powerIntervalFromScaled (2081569548622669141/1000000000000000000:ℚ) (29092089193234,29136797082320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (775529794103/411159552000:ℚ) (39882471574322,40136356483547), powerIntervalFromScaled (194253251947/102789888000:ℚ) (40048940672156,40304655384568)⟩,⟨powerIntervalFromScaled (885462660513550849/500000000000000000:ℚ) (22989720642306,23017257282489), powerIntervalFromScaled (72910434672557013/40000000000000000:ℚ) (23976420782141,24006589928383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (37290553695976,37516372979769), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069)⟩,⟨powerIntervalFromScaled (755866766596250849/500000000000000000:ℚ) (18256915862783,18272725977845), powerIntervalFromScaled (62406277758561013/40000000000000000:ℚ) (19114942075255,19132758732221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42515536916671,42798733169922), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755)⟩,⟨powerIntervalFromScaled (1017115927631000849/500000000000000000:ℚ) (28133422904259,28175299916200), powerIntervalFromScaled (83627094825305013/40000000000000000:ℚ) (29277689364327,29322950629976)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961)⟩ ![
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (40048940672156,40304655384568), powerIntervalFromScaled (259498740491/137053184000:ℚ) (40215785157988,40473337019672)⟩,⟨powerIntervalFromScaled (1778123976156689991/1000000000000000000:ℚ) (23125969839484,23153866415549), powerIntervalFromScaled (1830183451162288829/1000000000000000000:ℚ) (24118771496955,24149325323954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37611984289244,37841239835797)⟩,⟨powerIntervalFromScaled (1518338142452589991/1000000000000000000:ℚ) (18373215537660,18389294280040), powerIntervalFromScaled (1566973732774788829/1000000000000000000:ℚ) (19236718657448,19254824653381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456)⟩,⟨powerIntervalFromScaled (2043085718992189991/1000000000000000000:ℚ) (28311961672083,28354362374217), powerIntervalFromScaled (2099783924640688829/1000000000000000000:ℚ) (29463633187234,29509450555728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (259498740491/137053184000:ℚ) (40215785157988,40473337019672), powerIntervalFromScaled (389989717579/205579776000:ℚ) (40383005160699,40642401527562)⟩,⟨powerIntervalFromScaled (357063200031137951/200000000000000000:ℚ) (23262345286016,23290603290454), powerIntervalFromScaled (1837599613136618901/1000000000000000000:ℚ) (24261262564356,24292202664599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37611984289244,37841239835797), powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154)⟩,⟨powerIntervalFromScaled (304987182656257951/200000000000000000:ℚ) (18489625667383,18505974354759), powerIntervalFromScaled (1573783876495818901/1000000000000000000:ℚ) (19358618318643,19377015058841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42882004906544,43169341754456), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247)⟩,⟨powerIntervalFromScaled (410387595002257951/200000000000000000:ℚ) (28490821567369,28533748529776), powerIntervalFromScaled (2108889193105118901/1000000000000000000:ℚ) (29649919277017,29696295469155)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (40383005160699,40642401527562), powerIntervalFromScaled (781462648843/411159552000:ℚ) (40550600808970,40811849046730)⟩,⟨powerIntervalFromScaled (1792501374537497041/1000000000000000000:ℚ) (23398845383760,23427466301233), powerIntervalFromScaled (1845009332930207491/1000000000000000000:ℚ) (24403892340976,24435220298932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154), powerIntervalFromScaled (151584438607/82231910400:ℚ) (37934908670941,38167629274115)⟩,⟨powerIntervalFromScaled (1531526827520897041/1000000000000000000:ℚ) (18606144670933,18622764613626), powerIntervalFromScaled (1580587355668707491/1000000000000000000:ℚ) (19480639434087,19499328316310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094)⟩,⟨powerIntervalFromScaled (2060788607013497041/1000000000000000000:ℚ) (28670001237770,28713457025067), powerIntervalFromScaled (2117993158566607491/1000000000000000000:ℚ) (29836546254158,29883483985260)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (781462648843/411159552000:ℚ) (40550600808970,40811849046730), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (899840040448387231/500000000000000000:ℚ) (23535468540646,23564453847986), powerIntervalFromScaled (1852412590822779251/1000000000000000000:ℚ) (24546659189490,24578376581616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (37934908670941,38167629274115), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (769055433546937231/500000000000000000:ℚ) (18722770973904,18739663474888), powerIntervalFromScaled (1587384150920579251/1000000000000000000:ℚ) (19602780385607,19621762800086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43250175987705,43541687303094), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1034818799385137231/500000000000000000:ℚ) (28849499336359,28893486507700), powerIntervalFromScaled (2127095803648079251/1000000000000000000:ℚ) (30023512744519,30071014724424)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T3Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T3Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T3Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T3Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T3Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T3Pack4Fast.wy smallRowParametersB8T3Pack4Fast.wz smallRowParametersB8T3Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5247069273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3680109273129/8000000000000:ℚ)):ℝ)*|v|^p+(((275729/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4869572273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4574060273129/8000000000000:ℚ)):ℝ)*|v|^p+(((8757/40000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T2Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T3Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
