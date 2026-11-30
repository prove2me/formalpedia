-- Prove2me | solution 1 for Hlawka310.small_row_band_2_packet_21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:10:42.497976+00:00
-- url     : https://prove2.me/submissions/0c1384ce-02c3-425d-8484-1820b1128525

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

def smallRowParametersB2T21Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9548501273129/8000000000000:ℚ),(4582557273129/8000000000000:ℚ),(-17381/50000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8296580148377,8303857128591), powerIntervalFromScaled (1262888051/1606092000:ℚ) (5992611827482,6007035558511)⟩,⟨powerIntervalFromScaled (299630591373987231/500000000000000000:ℚ) (4706717183651,4712057510532), powerIntervalFromScaled (554773168374042781/500000000000000000:ℚ) (11650390650731,11653072933933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (134876767/377904000:ℚ) (1114149712847,1125687895355)⟩,⟨powerIntervalFromScaled (55707485642237231/500000000000000000:ℚ) (395720568844,397648374251), powerIntervalFromScaled (235094146723092781/500000000000000000:ℚ) (3293692448836,3299201286827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4495516583092,4512422403211), powerIntervalFromScaled (298356143/535364000:ℚ) (2878477218763,2895355788011)⟩,⟨powerIntervalFromScaled (143923860938037231/500000000000000000:ℚ) (1599745540830,1604163448986), powerIntervalFromScaled (365201432105042781/500000000000000000:ℚ) (6298036031873,6302419221949)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (5992611827482,6007035558511), powerIntervalFromScaled (527248807/803046000:ℚ) (4081277630226,4098485349355)⟩,⟨powerIntervalFromScaled (686154576990844223/1000000000000000000:ℚ) (5744635980292,5749429658360), powerIntervalFromScaled (558676370424994931/500000000000000000:ℚ) (11771040447044,11773933311300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134876767/377904000:ℚ) (1114149712847,1125687895355), powerIntervalFromScaled (273875517/1070728000:ℚ) (547988857335,555511414631)⟩,⟨powerIntervalFromScaled (332825699701744223/1000000000000000000:ℚ) (1980831095628,1985662881051), powerIntervalFromScaled (314608987267194931/500000000000000000:ℚ) (5057035338580,5062226261405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2878477218763,2895355788011), powerIntervalFromScaled (28611583/66920500:ℚ) (1636790785676,1650757748230)⟩,⟨powerIntervalFromScaled (441705892535844223/1000000000000000000:ℚ) (3004299251894,3009740540815), powerIntervalFromScaled (403092381899994931/500000000000000000:ℚ) (7282826384245,7286301898957)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (4081277630226,4098485349355), powerIntervalFromScaled (846107177/1606092000:ℚ) (2553436516490,2569854382572)⟩,⟨powerIntervalFromScaled (192558112706076279/250000000000000000:ℚ) (6809912546122,6813850737507), powerIntervalFromScaled (1123143859794942599/1000000000000000000:ℚ) (11860799724779,11863850466234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (547988857335,555511414631), powerIntervalFromScaled (198720233/1284873600:ℚ) (187664870014,191200562462)⟩,⟨powerIntervalFromScaled (133413821544176279/250000000000000000:ℚ) (3968352632474,3973875441813), powerIntervalFromScaled (768846466322542599/1000000000000000000:ℚ) (6791886004340,6795840876240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1636790785676,1650757748230), powerIntervalFromScaled (31885837/107072800:ℚ) (757611833906,766844952136)⟩,⟨powerIntervalFromScaled (147662495641476279/250000000000000000:ℚ) (4607518420191,4612894049952), powerIntervalFromScaled (878371099682442599/1000000000000000000:ℚ) (8262492436746,8264865730190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2553436516490,2569854382572), powerIntervalFromScaled (31885837/80304600:ℚ) (1398190215782,1411164636933)⟩,⟨powerIntervalFromScaled (851162092185650969/1000000000000000000:ℚ) (7888586550897,7891402331443), powerIntervalFromScaled (281761447807517783/250000000000000000:ℚ) (11921400302959,11924558214879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198720233/1284873600:ℚ) (187664870014,191200562462), powerIntervalFromScaled (85987307/1606092000:ℚ) (19590890099,20172862535)⟩,⟨powerIntervalFromScaled (713302159617350969/1000000000000000000:ℚ) (6082231471261,6086783804942), powerIntervalFromScaled (222295102304767783/250000000000000000:ℚ) (8412566511258,8414754985890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (757611833906,766844952136), powerIntervalFromScaled (44982853/267682000:ℚ) (223955263649,227985378938)⟩,⟨powerIntervalFromScaled (733738596972350969/1000000000000000000:ℚ) (6340412017832,6344760676235), powerIntervalFromScaled (236686212046617783/250000000000000000:ℚ) (9226183289482,9227301500818)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1398190215782,1411164636933), powerIntervalFromScaled (429326303/1606092000:ℚ) (601930536051,609924677105)⟩,⟨powerIntervalFromScaled (232115362667901071/250000000000000000:ℚ) (8965162341713,8966636136058), powerIntervalFromScaled (225841877032599081/200000000000000000:ℚ) (11955045400863,11958263014148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (19590890099,20172862535), powerIntervalFromScaled (101900903/2141456000:ℚ) (15240833132,15712092218)⟩,⟨powerIntervalFromScaled (216674296961176071/250000000000000000:ℚ) (8101390218885,8103957350830), powerIntervalFromScaled (198022041544639081/200000000000000000:ℚ) (9854792197341,9855009107757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (223955263649,227985378938), powerIntervalFromScaled (20502227/535364000:ℚ) (9596513766,9914754658)⟩,⟨powerIntervalFromScaled (217307012110776071/250000000000000000:ℚ) (8136230204501,8138755821695), powerIntervalFromScaled (202178291872699081/200000000000000000:ℚ) (10160456612960,10160700357370)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (601930536051,609924677105), powerIntervalFromScaled (650262169/3212184000:ℚ) (332961176312,338322371557)⟩,⟨powerIntervalFromScaled (1020013093309283611/1000000000000000000:ℚ) (10295465869066,10295917667075), powerIntervalFromScaled (3418783581165153/3125000000000000:ℚ) (11411469720168,11413740578040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101900903/2141456000:ℚ) (15240833132,15712092218), powerIntervalFromScaled (252211471/2569747200:ℚ) (71234854826,72907767380)⟩,⟨powerIntervalFromScaled (979426198940083611/1000000000000000000:ℚ) (9698690326760,9699136833980), powerIntervalFromScaled (6446838718432181/6250000000000000:ℚ) (10466204686996,10466923421329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (9596513766,9914754658), powerIntervalFromScaled (1138361/42829120:ℚ) (4408308972,4571162052)⟩,⟨powerIntervalFromScaled (986259859472883611/1000000000000000000:ℚ) (9798443497610,9798743718092), powerIntervalFromScaled (6462560960800931/6250000000000000:ℚ) (10503733954237,10504511928558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (650262169/3212184000:ℚ) (332961176312,338322371557), powerIntervalFromScaled (110467933/803046000:ℚ) (146216392258,149145826754)⟩,⟨powerIntervalFromScaled (1046532313524991117/1000000000000000000:ℚ) (10691193343535,10692270238841), powerIntervalFromScaled (1102664718664634071/1000000000000000000:ℚ) (11544363548373,11546862329350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252211471/2569747200:ℚ) (71234854826,72907767380), powerIntervalFromScaled (477677323/3212184000:ℚ) (172612350634,175933492766)⟩,⟨powerIntervalFromScaled (1014317325022591117/1000000000000000000:ℚ) (10211096054912,10211417520910), powerIntervalFromScaled (1061708996026334071/1000000000000000000:ℚ) (10919799161623,10921247295900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1138361/42829120:ℚ) (4408308972,4571162052), powerIntervalFromScaled (12240313/133841000:ℚ) (61286262459,62769851794)⟩,⟨powerIntervalFromScaled (1025633689119791117/1000000000000000000:ℚ) (10378939287291,10379521059622), powerIntervalFromScaled (1068391650611734071/1000000000000000000:ℚ) (11020948581445,11022563289373)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (146216392258,149145826754), powerIntervalFromScaled (46696259/642436800:ℚ) (37574401879,38572479716)⟩,⟨powerIntervalFromScaled (267942075339152167/250000000000000000:ℚ) (11072171140536,11073870737492), powerIntervalFromScaled (1110712532495191743/1000000000000000000:ℚ) (11668389235196,11671102813731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (172612350634,175933492766), powerIntervalFromScaled (853453743/4282912000:ℚ) (321965235808,327200962800)⟩,⟨powerIntervalFromScaled (258822691222177167/250000000000000000:ℚ) (10522861664255,10523669909599), powerIntervalFromScaled (1078536714756391743/1000000000000000000:ℚ) (11175073685065,11176944897612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (61286262459,62769851794), powerIntervalFromScaled (167385983/1070728000:ℚ) (192001687237,195598106324)⟩,⟨powerIntervalFromScaled (262112762634077167/250000000000000000:ℚ) (10720009797649,10721133085552), powerIntervalFromScaled (1089669323573891743/1000000000000000000:ℚ) (11344986547591,11347144256789)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (46696259/642436800:ℚ) (37574401879,38572479716), powerIntervalFromScaled (12545429/1606092000:ℚ) (324700649,340844280)⟩,⟨powerIntervalFromScaled (219058412210346319/200000000000000000:ℚ) (11431115081708,11433419486375), powerIntervalFromScaled (1118100785101774469/1000000000000000000:ℚ) (11782622480510,11785535658456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (321965235808,327200962800), powerIntervalFromScaled (1605006583/6424368000:ℚ) (521178928492,528457887794)⟩,⟨powerIntervalFromScaled (208482760441486319/200000000000000000:ℚ) (10629423447224,10630401292469), powerIntervalFromScaled (1082047013549374469/1000000000000000000:ℚ) (11228561612379,11230522595167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (192001687237,195598106324), powerIntervalFromScaled (118424731/535364000:ℚ) (402169940681,408283354808)⟩,⟨powerIntervalFromScaled (210886251101206319/200000000000000000:ℚ) (10809981998450,10811250886711), powerIntervalFromScaled (1095043368406474469/1000000000000000000:ℚ) (11427301235434,11429599123514)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439)⟩ ![
    ⟨⟨powerIntervalFromScaled (12545429/1606092000:ℚ) (324700649,340844280), powerIntervalFromScaled (183299579/3212184000:ℚ) (22441353287,23093269949)⟩,⟨powerIntervalFromScaled (1111651671366898363/1000000000000000000:ℚ) (11682889968472,11685628790884), powerIntervalFromScaled (2196586199730341/1953125000000000:ℚ) (11884212912640,11887305004396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (521178928492,528457887794), powerIntervalFromScaled (3859665103/12848736000:ℚ) (771752478802,781090113608)⟩,⟨powerIntervalFromScaled (1035851987000998363/1000000000000000000:ℚ) (10531245181944,10532066711376), powerIntervalFromScaled (8378907476443239/7812500000000000:ℚ) (11083283125200,11085001184862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (402169940681,408283354808), powerIntervalFromScaled (306312941/1070728000:ℚ) (695529531905,704288687760)⟩,⟨powerIntervalFromScaled (1043532129585798363/1000000000000000000:ℚ) (10646184935731,10647189605140), powerIntervalFromScaled (33887532992682331/31250000000000000:ℚ) (11264476840181,11266498316421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (183299579/3212184000:ℚ) (22441353287,23093269949), powerIntervalFromScaled (12240313/100380750:ℚ) (113105219188,115510436458)⟩,⟨powerIntervalFromScaled (1112980641913372409/1000000000000000000:ℚ) (11703419710173,11706194318631), powerIntervalFromScaled (562722932335762769/500000000000000000:ℚ) (11896540040496,11899653931328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (771752478802,781090113608), powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936)⟩,⟨powerIntervalFromScaled (1015906439465572409/1000000000000000000:ℚ) (10234612846604,10234970535255), powerIntervalFromScaled (525257376060012769/500000000000000000:ℚ) (10751031041269,10752204402012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (695529531905,704288687760), powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936)⟩,⟨powerIntervalFromScaled (1015906439465572409/1000000000000000000:ℚ) (10234612846604,10234970535255), powerIntervalFromScaled (529068523404862769/500000000000000000:ℚ) (10865856069303,10867215947098)⟩⟩]))

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (113105219188,115510436458), powerIntervalFromScaled (600080453/3212184000:ℚ) (280608815211,285356138521)⟩,⟨powerIntervalFromScaled (10991543861479/10000000000000:ℚ) (11490398241099,11492804187432), powerIntervalFromScaled (1119537792522027591/1000000000000000000:ℚ) (11804881997196,11807834264279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936), powerIntervalFromScaled (5158968977/12848736000:ℚ) (1431813151602,1444938364344)⟩,⟨powerIntervalFromScaled (1228995204457/1250000000000:ℚ) (9753681273899,9754047327269), powerIntervalFromScaled (1023354548804727591/1000000000000000000:ℚ) (10345065028708,10345593933668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936), powerIntervalFromScaled (445239899/1070728000:ℚ) (1542725899377,1556322590407)⟩,⟨powerIntervalFromScaled (9720577409593/10000000000000:ℚ) (9591497821760,9592099806591), powerIntervalFromScaled (1023354548804727591/1000000000000000000:ℚ) (10345065028708,10345593933668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (600080453/3212184000:ℚ) (280608815211,285356138521), powerIntervalFromScaled (80847089/321218400:ℚ) (529468663787,536823627090)⟩,⟨powerIntervalFromScaled (16829368554016647/15625000000000000:ℚ) (11152894790153,11154728892500), powerIntervalFromScaled (1113358120117101637/1000000000000000000:ℚ) (11709253037624,11712037824265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5158968977/12848736000:ℚ) (1431813151602,1444938364344), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1843329181272,1858021658129)⟩,⟨powerIntervalFromScaled (29529993261036419/31250000000000000:ℚ) (9200593401832,9201746969481), powerIntervalFromScaled (998237686478001637/1000000000000000000:ℚ) (9974074848506,9974113808975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (445239899/1070728000:ℚ) (1542725899377,1556322590407), powerIntervalFromScaled (257351689/535364000:ℚ) (2100873190803,2116318656474)⟩,⟨powerIntervalFromScaled (14361407570604147/15625000000000000:ℚ) (8832872726529,8834522395809), powerIntervalFromScaled (987146411700501637/1000000000000000000:ℚ) (9811408746010,9811689840739)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (529468663787,536823627090), powerIntervalFromScaled (1016861327/3212184000:ℚ) (862943979969,872927127864)⟩,⟨powerIntervalFromScaled (1053843750083425531/1000000000000000000:ℚ) (10801132340164,10802386856908), powerIntervalFromScaled (221434708526893681/200000000000000000:ℚ) (11613797341918,11616416127403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1843329181272,1858021658129), powerIntervalFromScaled (126632801/251936000:ℚ) (2310336528019,2326283738470)⟩,⟨powerIntervalFromScaled (908508089022825531/1000000000000000000:ℚ) (8683055387660,8684900636588), powerIntervalFromScaled (195157498177193681/200000000000000000:ℚ) (9645708568070,9646232146521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2100873190803,2116318656474), powerIntervalFromScaled (584166857/1070728000:ℚ) (2751104043390,2767823788691)⟩,⟨powerIntervalFromScaled (864354084000725531/1000000000000000000:ℚ) (8069177654428,8071782969999), powerIntervalFromScaled (190006617986573681/200000000000000000:ℚ) (9273381658363,9274434378436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (1016861327/3212184000:ℚ) (862943979969,872927127864), powerIntervalFromScaled (306312941/803046000:ℚ) (1283615887153,1296047248652)⟩,⟨powerIntervalFromScaled (1029977325315008257/1000000000000000000:ℚ) (10443595474090,10444278617754), powerIntervalFromScaled (275268685208597833/250000000000000000:ℚ) (11519910373438,11522367041176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126632801/251936000:ℚ) (2310336528019,2326283738470), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2833606564780,2850432268469)⟩,⟨powerIntervalFromScaled (874538823333308257/1000000000000000000:ℚ) (8209494235736,8211931822347), powerIntervalFromScaled (239083871507347833/250000000000000000:ℚ) (9364059672748,9364985558935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (584166857/1070728000:ℚ) (2751104043390,2767823788691), powerIntervalFromScaled (10212974/16730125:ℚ) (3494950074271,3512242111747)⟩,⟨powerIntervalFromScaled (808357839005508257/1000000000000000000:ℚ) (7311735495267,7315181197976), powerIntervalFromScaled (228064683623072833/250000000000000000:ℚ) (8735862311221,8737639063030)⟩⟩]))

private theorem firstRLLChecked : firstRLL.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1283615887153,1296047248652), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1793634591374,1808162955117)⟩,⟨powerIntervalFromScaled (1005731222979365929/1000000000000000000:ℚ) (10084332570521,10084460196828), powerIntervalFromScaled (1095107736985508883/1000000000000000000:ℚ) (11428288326009,11430587900512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2833606564780,2850432268469), powerIntervalFromScaled (310303069/513949440:ℚ) (3413845677988,3431114635423)⟩,⟨powerIntervalFromScaled (843436054948765929/1000000000000000000:ℚ) (7783431480813,7786366957898), powerIntervalFromScaled (940108669222808883/1000000000000000000:ℚ) (9131165154796,9132414108525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3494950074271,3512242111747), powerIntervalFromScaled (144618763/214145600:ℚ) (4333791238930,4350837192879)⟩,⟨powerIntervalFromScaled (751463799203165929/1000000000000000000:ℚ) (6567107593670,6571264357284), powerIntervalFromScaled (873974318273708883/1000000000000000000:ℚ) (8201696693215,8204143695865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1793634591374,1808162955117), powerIntervalFromScaled (821016319/1606092000:ℚ) (2394850014397,2410973882148)⟩,⟨powerIntervalFromScaled (6132902084517819/6250000000000000:ℚ) (9725490002555,9725897359188), powerIntervalFromScaled (1089299565184516389/1000000000000000000:ℚ) (11339329922003,11341478031209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3413845677988,3431114635423), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4051706018584,4068927971441)⟩,⟨powerIntervalFromScaled (2548340389354847/3125000000000000:ℚ) (7406592670788,7409939350534), powerIntervalFromScaled (927278456523116389/1000000000000000000:ℚ) (8948356314823,8949852615829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4333791238930,4350837192879), powerIntervalFromScaled (396278647/535364000:ℚ) (5268884891540,5284759104749)⟩,⟨powerIntervalFromScaled (2168393160196097/3125000000000000:ℚ) (5840148085156,5844876434745), powerIntervalFromScaled (835283900428916389/1000000000000000000:ℚ) (7672968375686,7676027291044)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2394850014397,2410973882148), powerIntervalFromScaled (74016923/128487360:ℚ) (3088889857499,3105973288479)⟩,⟨powerIntervalFromScaled (191337949936480919/200000000000000000:ℚ) (9369165159696,9370083865338), powerIntervalFromScaled (108366739130470909/100000000000000000:ℚ) (11253279514146,11255282111712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4051706018584,4068927971441), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4747793740860,4764426825359)⟩,⟨powerIntervalFromScaled (158168879198880919/200000000000000000:ℚ) (7079796556513,7083476542896), powerIntervalFromScaled (91798179088600909/100000000000000000:ℚ) (8816637114378,8818308164163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5268884891540,5284759104749), powerIntervalFromScaled (862020773/1070728000:ℚ) (6301387075987,6315064231219)⟩,⟨powerIntervalFromScaled (127156131081680919/200000000000000000:ℚ) (5134849732506,5140002422264), powerIntervalFromScaled (79626390359040909/100000000000000000:ℚ) (7151313477455,7154922424839)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (3088889857499,3105973288479), powerIntervalFromScaled (257351689/401523000:ℚ) (3877210213089,3894495282495)⟩,⟨powerIntervalFromScaled (932093679333781447/1000000000000000000:ℚ) (9016826153240,9018230463232), powerIntervalFromScaled (269555654295898929/250000000000000000:ℚ) (11170291624368,11172154829846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4747793740860,4764426825359), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5502675462155,5518129172799)⟩,⟨powerIntervalFromScaled (769730290303381447/1000000000000000000:ℚ) (6803379522475,6807323767366), powerIntervalFromScaled (228083057211873929/250000000000000000:ℚ) (8736898094078,8738673497542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6301387075987,6315064231219), powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016)⟩,⟨powerIntervalFromScaled (577270185681681447/1000000000000000000:ℚ) (4454737449564,4460161141466), powerIntervalFromScaled (189243223833698929/250000000000000000:ℚ) (6638084072998,6642178318000)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3877210213089,3894495282495), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4761130357043,4777747243771)⟩,⟨powerIntervalFromScaled (226886230662507217/250000000000000000:ℚ) (8669511130426,8671373870280), powerIntervalFromScaled (2095650402649037/1953125000000000:ℚ) (11090464430177,11092194430618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5502675462155,5518129172799), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6316883425841,6330521216004)⟩,⟨powerIntervalFromScaled (188066881356682217/250000000000000000:ℚ) (6577447163165,6581594890789), powerIntervalFromScaled (14225413769526671/15625000000000000:ℚ) (8710052422262,8711862712806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8662827576884,8668667554697)⟩,⟨powerIntervalFromScaled (129613222889357217/250000000000000000:ℚ) (3803104129099,3808640714294), powerIntervalFromScaled (11210268218789171/15625000000000000:ℚ) (6134444088119,6138956539071)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4761130357043,4777747243771), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5741857749449,5756833092997)⟩,⟨powerIntervalFromScaled (883100233781502381/1000000000000000000:ℚ) (8328044142654,8330337207603), powerIntervalFromScaled (1067923893688249031/1000000000000000000:ℚ) (11013858865916,11015461852626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6316883425841,6330521216004), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7190919696014,7202061280642)⟩,⟨powerIntervalFromScaled (738577415017002381/1000000000000000000:ℚ) (6402044310037,6406341985757), powerIntervalFromScaled (912348586808449031/1000000000000000000:ℚ) (8737128638166,8738903741491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8662827576884,8668667554697), powerIntervalFromScaled (107041121/107072800:ℚ) (9993699147626,9993728719818)⟩,⟨powerIntervalFromScaled (459410671099402381/1000000000000000000:ℚ) (3183185624611,3188673377373), powerIntervalFromScaled (677754171704149031/1000000000000000000:ℚ) (5641430921333,5646292504161)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5741857749449,5756833092997), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6820506634791,6832770586394)⟩,⟨powerIntervalFromScaled (858807616501157401/1000000000000000000:ℚ) (7993089985011,7995784723366), powerIntervalFromScaled (26576973158646779/25000000000000000:ℚ) (10940510294666,10941992421476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7190919696014,7202061280642), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8125259613976,8133183024648)⟩,⟨powerIntervalFromScaled (728766372675757401/1000000000000000000:ℚ) (6277279942836,6281679890560), powerIntervalFromScaled (22954318292234279/25000000000000000:ℚ) (8819336144191,8821003642763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993699147626,9993728719818), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11418715561377,11425863577814)⟩,⟨powerIntervalFromScaled (399498317359157401/1000000000000000000:ℚ) (2591494612595,2596765744315), powerIntervalFromScaled (15947369663204279/25000000000000000:ℚ) (5159998189718,5165138142595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6820506634791,6832770586394), powerIntervalFromScaled (144618763/160609200:ℚ) (7998112273759,8006504535950)⟩,⟨powerIntervalFromScaled (417354238648928051/500000000000000000:ℚ) (7665190432438,7668257949668), powerIntervalFromScaled (264610134336398721/250000000000000000:ℚ) (10870436023685,10871803379083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8125259613976,8133183024648), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9120354681702,9124298113411)⟩,⟨powerIntervalFromScaled (361464559775878051/500000000000000000:ℚ) (6203423554215,6207882291439), powerIntervalFromScaled (231991309856773721/250000000000000000:ℚ) (8958111761377,8959595003642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11418715561377,11425863577814), powerIntervalFromScaled (151167271/133841000:ℚ) (12944385317013,12960152688556)⟩,⟨powerIntervalFromScaled (169671831018628051/500000000000000000:ℚ) (2038184029227,2043067962772), powerIntervalFromScaled (149654911171748721/250000000000000000:ℚ) (4699303510626,4704646585451)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (7998112273759,8006504535950), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9275642087363,9278917152546)⟩,⟨powerIntervalFromScaled (405419549873255069/500000000000000000:ℚ) (7344789347041,7348200753065), powerIntervalFromScaled (263502566406643507/250000000000000000:ℚ) (10803640346810,10804898935353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9120354681702,9124298113411), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10175798474430,10176634993500)⟩,⟨powerIntervalFromScaled (360533657825555069/500000000000000000:ℚ) (6179925906077,6184403070886), powerIntervalFromScaled (235446506208068507/250000000000000000:ℚ) (9155152085278,9156368173227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12944385317013,12960152688556), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14571455606277,14597355262656)⟩,⟨powerIntervalFromScaled (139497644367755069/500000000000000000:ℚ) (1527868436268,1532193832299), powerIntervalFromScaled (139845740325293507/250000000000000000:ℚ) (4253085909586,4258560922152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9275642087363,9278917152546), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10650836297248,10654004554263)⟩,⟨powerIntervalFromScaled (786914866998940637/1000000000000000000:ℚ) (7028085991787,7031816667286), powerIntervalFromScaled (1049788977295455777/1000000000000000000:ℚ) (10740118041479,10741273771614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10175798474430,10176634993500), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11288058215972,11294511306415)⟩,⟨powerIntervalFromScaled (722864191783740637/1000000000000000000:ℚ) (6202603626204,6207063008698), powerIntervalFromScaled (959773338588755777/1000000000000000000:ℚ) (9413642090808,9414498065862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14571455606277,14597355262656), powerIntervalFromScaled (674132563/535364000:ℚ) (16300608613800,16338221565991)⟩,⟨powerIntervalFromScaled (218493165826140637/1000000000000000000:ℚ) (1066232560993,1069830033418), powerIntervalFromScaled (520207625404055777/1000000000000000000:ℚ) (3822062684004,3827598228698)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10650836297248,10654004554263), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12123042173950,12134056432663)⟩,⟨powerIntervalFromScaled (381406866422357219/500000000000000000:ℚ) (6713601090356,6717627564770), powerIntervalFromScaled (523046924684436723/500000000000000000:ℚ) (10684611771281,10685678087124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11288058215972,11294511306415), powerIntervalFromScaled (950273073/856582400:ℚ) (12461435273857,12474376818278)⟩,⟨powerIntervalFromScaled (364390847141607219/500000000000000000:ℚ) (6277474169294,6281873960685), powerIntervalFromScaled (491185828748236723/500000000000000000:ℚ) (9741646025523,9742029726831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16300608613800,16338221565991), powerIntervalFromScaled (283545721/214145600:ℚ) (18132494631330,18183467178158)⟩,⟨powerIntervalFromScaled (78936329147607219/500000000000000000:ℚ) (660921392803,663628753770), powerIntervalFromScaled (240558308856836723/500000000000000000:ℚ) (3406971109715,3412495770645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12123042173950,12134056432663), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (738882084953656061/1000000000000000000:ℚ) (6405931298353,6410225728733), powerIntervalFromScaled (521537891302612769/500000000000000000:ℚ) (10639344189054,10640337906094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12461435273857,12474376818278), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (738882084953656061/1000000000000000000:ℚ) (6405931298353,6410225728733), powerIntervalFromScaled (504618236307262769/500000000000000000:ℚ) (10136022252882,10136228631485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18132494631330,18183467178158), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (221065268433612769/500000000000000000:ℚ) (3008550852932,3013993428483)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T21Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T21Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8296580148377,8303857128591), powerIntervalFromScaled (747879557/803046000:ℚ) (8593386373789,8599504468256)⟩,⟨powerIntervalFromScaled (275248695474357219/500000000000000000:ℚ) (4154033672929,4159528667510), powerIntervalFromScaled (429975223412912769/500000000000000000:ℚ) (8008748679578,8011425103523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (3224389291/6424368000:ℚ) (2303108178604,2319039611920)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (115951980596112769/500000000000000000:ℚ) (1163925617288,1167698656580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4495516583092,4512422403211), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5129046175921,5145148801969)⟩,⟨powerIntervalFromScaled (85195517210107219/500000000000000000:ℚ) (739471799807,742375468664), powerIntervalFromScaled (257257440098562769/500000000000000000:ℚ) (3760667111158,3766205508937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8593386373789,8599504468256), powerIntervalFromScaled (25337329/26768200:ℚ) (8895733023328,8900621312733)⟩,⟨powerIntervalFromScaled (171344726190005069/500000000000000000:ℚ) (2067827434460,2072737364023), powerIntervalFromScaled (612035317305055777/1000000000000000000:ℚ) (4855113123451,4860394787785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3224389291/6424368000:ℚ) (2303108178604,2319039611920), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2753144882944,2769867388187)⟩,⟨powerIntervalFromScaled (1040075149544223/1000000000000000000:ℚ) (407398828,413642946), powerIntervalFromScaled (143169183569244931/500000000000000000:ℚ) (1587415621160,1591818011591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5129046175921,5145148801969), powerIntervalFromScaled (829583349/1070728000:ℚ) (5807045730033,5821882518253)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (304161437857055777/1000000000000000000:ℚ) (1734943581616,1739522480939)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8895733023328,8900621312733), powerIntervalFromScaled (49037531/50190375:ℚ) (9517094254161,9519306029878)⟩,⟨powerIntervalFromScaled (4878237339982217/250000000000000000:ℚ) (30469930486,30736727053), powerIntervalFromScaled (109260450953123721/250000000000000000:ℚ) (2957728784563,2963155384496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2753144882944,2769867388187), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (33737435167926279/250000000000000000:ℚ) (524657461382,526989699706), powerIntervalFromScaled (148686466169617783/250000000000000000:ℚ) (4654617444683,4659976709198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5807045730033,5821882518253), powerIntervalFromScaled (461763727/535364000:ℚ) (7297792078448,7308593026666)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72338944992392783/250000000000000000:ℚ) (1612095363459,1616528670864)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9517094254161,9519306029878), powerIntervalFromScaled (265613603/267682000:ℚ) (9836131762755,9836894788609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (28855270448598929/250000000000000000:ℚ) (416837526823,418835439734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4361829938929,4378853597112)⟩,⟨powerIntervalFromScaled (107595759338826071/250000000000000000:ℚ) (2891647229418,2897051087735), powerIntervalFromScaled (121976853695559081/200000000000000000:ℚ) (4830021341354,4835313409805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7297792078448,7308593026666), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8111168413583,8119144246308)⟩,⟨powerIntervalFromScaled (14088493108926071/250000000000000000:ℚ) (145123583985,146050863573), powerIntervalFromScaled (51662742724979081/200000000000000000:ℚ) (1364138702201,1368233931536)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9836131762755,9836894788609), powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997744679023,9997755266199)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (154390943708903/3125000000000000:ℚ) (119571154589,120370239367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4361829938929,4378853597112), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4668190670217,4684916764646)⟩,⟨powerIntervalFromScaled (518225299213483611/1000000000000000000:ℚ) (3800647382705,3806184092341), powerIntervalFromScaled (14571173934801/24414062500000:ℚ) (4678702988123,4684053606265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8111168413583,8119144246308), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8534988191679,8541338144405)⟩,⟨powerIntervalFromScaled (132583161237583611/1000000000000000000:ℚ) (511172862491,513465275701), powerIntervalFromScaled (693441990325153/3125000000000000:ℚ) (1090799861527,1094442708171)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997744679023,9997755266199), powerIntervalFromScaled (42987789/42829120:ℚ) (10078702584664,10079075287219)⟩,⟨powerIntervalFromScaled (24003145577291117/1000000000000000000:ℚ) (41327935005,41670688406), powerIntervalFromScaled (52274608938997991/1000000000000000000:ℚ) (129930460526,130782423424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4668190670217,4684916764646), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4825513502041,4842049737976)⟩,⟨powerIntervalFromScaled (547705700501591117/1000000000000000000:ℚ) (4123067999388,4128568515604), powerIntervalFromScaled (585230009819597991/1000000000000000000:ℚ) (4545430049062,4550826144472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8534988191679,8541338144405), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8751196681158,8756678973804)⟩,⟨powerIntervalFromScaled (156242776918791117/1000000000000000000:ℚ) (650903948764,653585295273), powerIntervalFromScaled (198550257673397991/1000000000000000000:ℚ) (926141346958,929463138898)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (42987789/42829120:ℚ) (10078702584664,10079075287219), powerIntervalFromScaled (404540561/401523000:ℚ) (10159994832968,10160755559460)⟩,⟨powerIntervalFromScaled (3500789563345097/100000000000000000:ℚ) (72019791091,72556423555), powerIntervalFromScaled (60962223042534071/1000000000000000000:ℚ) (162920699162,163933157125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4825513502041,4842049737976), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405)⟩,⟨powerIntervalFromScaled (55089107023895097/100000000000000000:ℚ) (4158406368917,4163900555740), powerIntervalFromScaled (586281131304834071/1000000000000000000:ℚ) (4557450033598,4562842266011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8751196681158,8756678973804), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8970276760899,8974854393718)⟩,⟨powerIntervalFromScaled (15359801220765097/100000000000000000:ℚ) (634753662953,637392577177), powerIntervalFromScaled (193712813393134071/1000000000000000000:ℚ) (893125083431,896377417347)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10159994832968,10160755559460), powerIntervalFromScaled (2161629763/2141456000:ℚ) (10200770354854,10201726873461)⟩,⟨powerIntervalFromScaled (11959543455652167/250000000000000000:ℚ) (114032004551,114802265252), powerIntervalFromScaled (60392477341263523/1000000000000000000:ℚ) (160684783907,161686709060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405), powerIntervalFromScaled (37350239243/51394944000:ℚ) (5066691599972,5082890343609)⟩,⟨powerIntervalFromScaled (139930456701952167/250000000000000000:ℚ) (4256878212823,4262352390859), powerIntervalFromScaled (577831414088963523/1000000000000000000:ℚ) (4461112753827,4466534595921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8970276760899,8974854393718), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9080895004098,9085006311521)⟩,⟨powerIntervalFromScaled (39877557504152167/250000000000000000:ℚ) (671035351672,673768745359), powerIntervalFromScaled (179364284548163523/1000000000000000000:ℚ) (797488876978,800529369560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (2161629763/2141456000:ℚ) (10200770354854,10201726873461), powerIntervalFromScaled (3248564801/3212184000:ℚ) (10241632167989,10242785668040)⟩,⟨powerIntervalFromScaled (5136371990270471/100000000000000000:ℚ) (126612200889,127447367006), powerIntervalFromScaled (31662837530184799/500000000000000000:ℚ) (172300800126,173356946917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37350239243/51394944000:ℚ) (5066691599972,5082890343609), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5148472082285,5164544035926)⟩,⟨powerIntervalFromScaled (55918788311410471/100000000000000000:ℚ) (4250903246813,4256378737387), powerIntervalFromScaled (288366775274284799/500000000000000000:ℚ) (4448644247559,4454069694588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9080895004098,9085006311521), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9192232767787,9195868355612)⟩,⟨powerIntervalFromScaled (15605545114550471/100000000000000000:ℚ) (649755767711,652434117700), powerIntervalFromScaled (87656605067984799/500000000000000000:ℚ) (771122607098,774101737383)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (13/64:ℚ) (335379100676,340767652159)⟩ ![
    ⟨⟨powerIntervalFromScaled (3248564801/3212184000:ℚ) (10241632167989,10242785668040), powerIntervalFromScaled (1301873983/1284873600:ℚ) (10282580291902,10283931964644)⟩,⟨powerIntervalFromScaled (54331283544182431/1000000000000000000:ℚ) (137523026163,138412945031), powerIntervalFromScaled (16426604349242039/250000000000000000:ℚ) (181917974889,183018113196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5148472082285,5164544035926), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5230947591323,5246885510517)⟩,⟨powerIntervalFromScaled (558035928956882431/1000000000000000000:ℚ) (4238021751997,4243500029284), powerIntervalFromScaled (143755606491842039/250000000000000000:ℚ) (4429233213905,4434664168432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9192232767787,9195868355612), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9304290587311,9307441013693)⟩,⟨powerIntervalFromScaled (151980378639282431/1000000000000000000:ℚ) (624939880697,627552708944), powerIntervalFromScaled (42661589354292039/250000000000000000:ℚ) (741103111539,744010718959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (335379100676,340767652159), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (1301873983/1284873600:ℚ) (10282580291902,10283931964644), powerIntervalFromScaled (543467519/535364000:ℚ) (10323614746090,10325165784685)⟩,⟨powerIntervalFromScaled (56745394165181729/1000000000000000000:ℚ) (146609475549,147543987716), powerIntervalFromScaled (67539920629591743/1000000000000000000:ℚ) (189437722508,190571720492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5230947591323,5246885510517), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5314118801566,5329915383467)⟩,⟨powerIntervalFromScaled (556270434286981729/1000000000000000000:ℚ) (4218303800059,4223786228868), powerIntervalFromScaled (572703190687491743/1000000000000000000:ℚ) (4402967228757,4408405431894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9304290587311,9307441013693), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9417068995369,9419724771022)⟩,⟨powerIntervalFromScaled (147289495531481729/1000000000000000000:ℚ) (596760364195,599296983153), powerIntervalFromScaled (165368891088691743/1000000000000000000:ℚ) (707619761662,710445425526)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (23/128:ℚ) (258299196598,262771267973)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10323614746090,10325165784685), powerIntervalFromScaled (13055460769/12848736000:ℚ) (10344164353120,10345815522678)⟩,⟨powerIntervalFromScaled (12135607743806319/200000000000000000:ℚ) (161804205708,162811410002), powerIntervalFromScaled (33100191644920069/500000000000000000:ℚ) (183934259587,185043522067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5314118801566,5329915383467), powerIntervalFromScaled (76673304691/102789888000:ℚ) (5355965504225,5371688660754)⟩,⟨powerIntervalFromScaled (111618144982286319/200000000000000000:ℚ) (4238634212811,4244112358934), powerIntervalFromScaled (283574988871120069/500000000000000000:ℚ) (4340279450902,4345733998675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9417068995369,9419724771022), powerIntervalFromScaled (33404586833/34263296000:ℚ) (9473728585848,9476133462886)⟩,⟨powerIntervalFromScaled (29529248939646319/200000000000000000:ℚ) (598888786541,601431230587), powerIntervalFromScaled (78427479180970069/500000000000000000:ℚ) (654660737013,657351866651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/128:ℚ) (258299196598,262771267973), powerIntervalFromScaled (11/64:ℚ) (234964945627,239139296714)⟩ ![
    ⟨⟨powerIntervalFromScaled (13055460769/12848736000:ℚ) (10344164353120,10345815522678), powerIntervalFromScaled (6533850541/6424368000:ℚ) (10364735550016,10366487149543)⟩,⟨powerIntervalFromScaled (61408831927652763/1000000000000000000:ℚ) (164680284510,165700998766), powerIntervalFromScaled (66776802734588837/1000000000000000000:ℚ) (186296091929,187415999806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76673304691/102789888000:ℚ) (5355965504225,5371688660754), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5397986383150,5413634266847)⟩,⟨powerIntervalFromScaled (556694120197252763/1000000000000000000:ℚ) (4223033053934,4228514499637), powerIntervalFromScaled (565596687624088837/1000000000000000000:ℚ) (4322796677302,4328255541307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33404586833/34263296000:ℚ) (9473728585848,9476133462886), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9530568522035,9532720110440)⟩,⟨powerIntervalFromScaled (144785535837952763/1000000000000000000:ℚ) (581889911417,584385510887), powerIntervalFromScaled (153820379461788837/1000000000000000000:ℚ) (636106537142,638749029400)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (234964945627,239139296714), powerIntervalFromScaled (21/128:ℚ) (212799137035,216680470122)⟩ ![
    ⟨⟨powerIntervalFromScaled (6533850541/6424368000:ℚ) (10364735550016,10366487149543), powerIntervalFromScaled (871996093/856582400:ℚ) (10385328339205,10387180667949)⟩,⟨powerIntervalFromScaled (31002216926979467/500000000000000000:ℚ) (167036289589,168068014192), powerIntervalFromScaled (13443859822820017/200000000000000000:ℚ) (188115725740,189243804286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5397986383150,5413634266847), powerIntervalFromScaled (77236969321/102789888000:ℚ) (5440181521438,5455752277635)⟩,⟨powerIntervalFromScaled (277573636442679467/500000000000000000:ℚ) (4205775104818,4211260099480), powerIntervalFromScaled (112778843160140017/200000000000000000:ℚ) (4303660815249,4309124281661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9530568522035,9532720110440), powerIntervalFromScaled (33592475043/34263296000:ℚ) (9587588869783,9589484773667)⟩,⟨powerIntervalFromScaled (70887011641079467/500000000000000000:ℚ) (564165352731,566611309382), powerIntervalFromScaled (30127200382440017/200000000000000000:ℚ) (616821264298,619412336892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/128:ℚ) (212799137035,216680470122), powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406)⟩ ![
    ⟨⟨powerIntervalFromScaled (871996093/856582400:ℚ) (10385328339205,10387180667949), powerIntervalFromScaled (3273045427/3212184000:ℚ) (10405942723114,10407896080560)⟩,⟨powerIntervalFromScaled (31232776004406091/500000000000000000:ℚ) (168867672359,169907920846), powerIntervalFromScaled (33764333443429961/500000000000000000:ℚ) (189391270492,190525060717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77236969321/102789888000:ℚ) (5440181521438,5455752277635), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5482551001920,5498042768764)⟩,⟨powerIntervalFromScaled (276725441594206091/500000000000000000:ℚ) (4186874795188,4192363554303), powerIntervalFromScaled (281021674331779961/500000000000000000:ℚ) (4282887880831,4288356198469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33592475043/34263296000:ℚ) (9587588869783,9589484773667), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9644789694787,9646427512400)⟩,⟨powerIntervalFromScaled (69306204412406091/500000000000000000:ℚ) (545747538692,548141020099), powerIntervalFromScaled (73651306914529961/500000000000000000:ℚ) (596838587026,599375420268)⟩⟩]))

private theorem secondLRRLRLChecked : secondLRRLRL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) false)=true :=
  by decide +kernel

private def secondLRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406), powerIntervalFromScaled (19/128:ℚ) (171944359886,175255839847)⟩ ![
    ⟨⟨powerIntervalFromScaled (3273045427/3212184000:ℚ) (10405942723114,10407896080560), powerIntervalFromScaled (13104422021/12848736000:ℚ) (10426578704165,10428633390039)⟩,⟨powerIntervalFromScaled (31396461411110393/500000000000000000:ℚ) (170171741467,171218041216), powerIntervalFromScaled (33852867084307833/500000000000000000:ℚ) (190122573239,191259632255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5482551001920,5498042768764), powerIntervalFromScaled (77800633951/102789888000:ℚ) (5525094907169,5540505815638)⟩,⟨powerIntervalFromScaled (275802840131160393/500000000000000000:ℚ) (4166347490567,4171840192760), powerIntervalFromScaled (280022453144007833/500000000000000000:ℚ) (4260494860507,4265968237931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9644789694787,9646427512400), powerIntervalFromScaled (33780363253/34263296000:ℚ) (9702171062580,9703548386326)⟩,⟨powerIntervalFromScaled (67650711596760393/500000000000000000:ℚ) (526670907643,529009047223), powerIntervalFromScaled (71910518500657833/500000000000000000:ℚ) (576194141730,578673878575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/128:ℚ) (171944359886,175255839847), powerIntervalFromScaled (9/64:ℚ) (153240373033,156276103836)⟩ ![
    ⟨⟨powerIntervalFromScaled (13104422021/12848736000:ℚ) (10426578704165,10428633390039), powerIntervalFromScaled (2186110389/2141456000:ℚ) (10447236284782,10449392599045)⟩,⟨powerIntervalFromScaled (62987314291793657/1000000000000000000:ℚ) (170947612404,171997505246), powerIntervalFromScaled (67751365956941623/1000000000000000000:ℚ) (190311182700,191449084076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77800633951/102789888000:ℚ) (5525094907169,5540505815638), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5567813319493,5583141493418)⟩,⟨powerIntervalFromScaled (549612424854493657/1000000000000000000:ℚ) (4144209514125,4149706298233), powerIntervalFromScaled (557899745656541623/1000000000000000000:ℚ) (4236499738130,4241978340794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33780363253/34263296000:ℚ) (9702171062580,9703548386326), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9759733038537,9760847454987)⟩,⟨powerIntervalFromScaled (131841828697593657/1000000000000000000:ℚ) (506972008845,509251906327), powerIntervalFromScaled (140192130115441623/1000000000000000000:ℚ) (554925628975,557345375509)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (153240373033,156276103836), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (2186110389/2141456000:ℚ) (10447236284782,10449392599045), powerIntervalFromScaled (164264287/160609200:ℚ) (10488616254390,10490976726271)⟩,⟨powerIntervalFromScaled (15242306854854529/250000000000000000:ℚ) (162948248774,163960836225), powerIntervalFromScaled (69519908651974469/1000000000000000000:ℚ) (197667051297,198837587491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5567813319493,5583141493418), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5653773993313,5668931041158)⟩,⟨powerIntervalFromScaled (135793448982679529/250000000000000000:ℚ) (4072958145953,4078466855100), powerIntervalFromScaled (557462205180874469/1000000000000000000:ℚ) (4231610877698,4237090519937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9759733038537,9760847454987), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875399075656,9875980413945)⟩,⟨powerIntervalFromScaled (30617214663004529/250000000000000000:ℚ) (454829997330,456950027954), powerIntervalFromScaled (138270233276474469/1000000000000000000:ℚ) (543765991843,546153772177)⟩⟩])

private theorem secondLRRLRRChecked : secondLRRLRR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) true)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split secondLRRLRL secondLRRLRR

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRRLRLChecked secondLRRLRRChecked

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (7/64:ℚ) (89721284103,91728924174)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10488616254390,10490976726271), powerIntervalFromScaled (6582811793/6424368000:ℚ) (10530082651274,10532648483477)⟩,⟨powerIntervalFromScaled (60696150014098363/1000000000000000000:ℚ) (161875287289,162882826405), powerIntervalFromScaled (68710595073988793/1000000000000000000:ℚ) (194289794090,195445399170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5653773993313,5668931041158), powerIntervalFromScaled (39604897763/51394944000:ℚ) (5740433676706,5755412008527)⟩,⟨powerIntervalFromScaled (538419797509098363/1000000000000000000:ℚ) (4020604116685,4026120394689), powerIntervalFromScaled (552194821181688793/1000000000000000000:ℚ) (4172897984430,4178389444837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875399075656,9875980413945), powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991788325999,9991826862703)⟩,⟨powerIntervalFromScaled (114778312091498363/1000000000000000000:ℚ) (413425719848,415412417284), powerIntervalFromScaled (130032312947388793/1000000000000000000:ℚ) (496764956458,499014223987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/64:ℚ) (89721284103,91728924174), powerIntervalFromScaled (3/32:ℚ) (64609862787,66157503124)⟩ ![
    ⟨⟨powerIntervalFromScaled (6582811793/6424368000:ℚ) (10530082651274,10532648483477), powerIntervalFromScaled (1099175351/1070728000:ℚ) (10571635494738,10574407891868)⟩,⟨powerIntervalFromScaled (29952515881511097/500000000000000000:ℚ) (158779726439,159772640278), powerIntervalFromScaled (67395745255972797/1000000000000000000:ℚ) (188842886913,189974223162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39604897763/51394944000:ℚ) (5740433676706,5755412008527), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5827793018940,5842584988320)⟩,⟨powerIntervalFromScaled (266543661058911097/500000000000000000:ℚ) (3962138507526,3967662025009), powerIntervalFromScaled (546360642712772797/1000000000000000000:ℚ) (4108175033719,4113678081125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991788325999,9991826862703), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10108387272395,10108901306937)⟩,⟨powerIntervalFromScaled (53227845128061097/500000000000000000:ℚ) (370072042083,371912397022), powerIntervalFromScaled (121225177783472797/1000000000000000000:ℚ) (448048777351,450147374641)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (64609862787,66157503124), powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1099175351/1070728000:ℚ) (10571635494738,10574407891868), powerIntervalFromScaled (1654883183/1606092000:ℚ) (10655000598471,10658189746854)⟩,⟨powerIntervalFromScaled (13602627461202411/250000000000000000:ℚ) (137818257779,138709639501), powerIntervalFromScaled (1053976568127103/15625000000000000:ℚ) (189085225046,190217646036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5827793018940,5842584988320), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6004613257014,6019009337901)⟩,⟨powerIntervalFromScaled (129582137685027411/250000000000000000:ℚ) (3801761868632,3807298522112), powerIntervalFromScaled (4233115218280739/7812500000000000:ℚ) (4058233840734,4063744781485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10108387272395,10108901306937), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10343651847813,10345300517759)⟩,⟨powerIntervalFromScaled (21424858188577411/250000000000000000:ℚ) (268946352289,270413660334), powerIntervalFromScaled (3555603831076081/31250000000000000:ℚ) (408140981055,410110222171)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654883183/1606092000:ℚ) (10655000598471,10658189746854), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (41851065532172409/1000000000000000000:ℚ) (93663004640,94323602335), powerIntervalFromScaled (31094970076562769/500000000000000000:ℚ) (167772279158,168807432939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6004613257014,6019009337901), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (486512899131972409/1000000000000000000:ℚ) (3463357785819,3468888197913), powerIntervalFromScaled (263614337149412769/500000000000000000:ℚ) (3898221257326,3903751203355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10343651847813,10345300517759), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (41851065532172409/1000000000000000000:ℚ) (93663004640,94323602335), powerIntervalFromScaled (46662407609462769/500000000000000000:ℚ) (304892493733,306498053149)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (1679363809/1606092000:ℚ) (10991922715961,10996827431666)⟩,⟨powerIntervalFromScaled (140036284167/5000000000000:ℚ) (51862211676,52274468140), powerIntervalFromScaled (48571413357927591/1000000000000000000:ℚ) (116613549602,117397293359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (10676263307/12848736000:ℚ) (6740007717113,6752503299760)⟩,⟨powerIntervalFromScaled (56554958753/125000000000:ℚ) (3112356223642,3117827437538), powerIntervalFromScaled (494180537583627591/1000000000000000000:ℚ) (3543986593004,3549522834136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (4539606761/4282912000:ℚ) (11313361277668,11319948389890)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48571413357927591/1000000000000000000:ℚ) (116613549602,117397293359)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679363809/1606092000:ℚ) (10991922715961,10996827431666), powerIntervalFromScaled (845802061/803046000:ℚ) (11162462930481,11168254777627)⟩,⟨powerIntervalFromScaled (435514762605169/31250000000000000:ℚ) (18567492809,18744036518), powerIntervalFromScaled (42226730042101637/1000000000000000000:ℚ) (94902935491,95570387004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/12848736000:ℚ) (6740007717113,6752503299760), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7124642354459,7135991458688)⟩,⟨powerIntervalFromScaled (1629542204286193/3906250000000000:ℚ) (2761877652016,2767230185223), powerIntervalFromScaled (467418229926901637/1000000000000000000:ℚ) (3265174702486,3270678641008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4539606761/4282912000:ℚ) (11313361277668,11319948389890), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11815457481674,11824758765388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (404015049786989/7812500000000000:ℚ) (127884704322,128726327118)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11162462930481,11168254777627), powerIntervalFromScaled (113589629/107072800:ℚ) (11334390863220,11341089566288)⟩,⟨powerIntervalFromScaled (7027506241025531/1000000000000000000:ℚ) (6778622478,6853458754), powerIntervalFromScaled (8774823193013681/200000000000000000:ℚ) (100401599810,101099154554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7124642354459,7135991458688), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7520620040897,7530687332677)⟩,⟨powerIntervalFromScaled (388067729602125531/1000000000000000000:ℚ) (2483110161877,2488320801106), powerIntervalFromScaled (89531234713453681/200000000000000000:ℚ) (3064049621355,3069508167222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11815457481674,11824758765388), powerIntervalFromScaled (4727494971/4282912000:ℚ) (12329085935738,12341268440154)⟩,⟨powerIntervalFromScaled (4285067830846319/200000000000000000:ℚ) (34964671567,35263522254), powerIntervalFromScaled (92990381145574469/1000000000000000000:ℚ) (303285880269,304885403167)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (113589629/107072800:ℚ) (11334390863220,11341089566288), powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448)⟩,⟨powerIntervalFromScaled (8048738435408257/1000000000000000000:ℚ) (8276821237,8365683615), powerIntervalFromScaled (13482513127322833/250000000000000000:ℚ) (136030985571,136913496765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7520620040897,7530687332677), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002)⟩,⟨powerIntervalFromScaled (365919537180008257/1000000000000000000:ℚ) (2277379506936,2282455455714), powerIntervalFromScaled (108826783685397833/250000000000000000:ℚ) (2940467873590,2945888749745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4727494971/4282912000:ℚ) (12329085935738,12341268440154), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459)⟩,⟨powerIntervalFromScaled (11384863685627167/250000000000000000:ℚ) (106060066579,106788123759), powerIntervalFromScaled (127368748165691743/1000000000000000000:ℚ) (481862056344,484066031997)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448), powerIntervalFromScaled (1148136603/1070728000:ℚ) (11594887359458,11602983589152)⟩,⟨powerIntervalFromScaled (26249159575865929/1000000000000000000:ℚ) (47142772651,47524336449), powerIntervalFromScaled (5352577688654903/100000000000000000:ℚ) (134532909865,135407958521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8135936620883,8143820234850)⟩,⟨powerIntervalFromScaled (372165495006065929/1000000000000000000:ℚ) (2334818556458,2339934822521), powerIntervalFromScaled (41149871965984903/100000000000000000:ℚ) (2706866465670,2712194495411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13121212292329,13138035864887)⟩,⟨powerIntervalFromScaled (8113089677615097/100000000000000000:ℚ) (248114131899,249498051013), powerIntervalFromScaled (127256067997634071/1000000000000000000:ℚ) (481234813913,483436868186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1148136603/1070728000:ℚ) (11594887359458,11602983589152), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11682414680431,11690986742685)⟩,⟨powerIntervalFromScaled (34232248890202009/1000000000000000000:ℚ) (69683729966,70206439430), powerIntervalFromScaled (63980589755008883/1000000000000000000:ℚ) (174929657583,175997908201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8135936620883,8143820234850), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8346753796060,8353838312130)⟩,⟨powerIntervalFromScaled (367947091945702009/1000000000000000000:ℚ) (2295975002917,2301064240315), powerIntervalFromScaled (409875663612508883/1000000000000000000:ℚ) (2691168400690,2696489130902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13121212292329,13138035864887), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13391050360231,13409507440508)⟩,⟨powerIntervalFromScaled (88651903532091117/1000000000000000000:ℚ) (282692646130,284213631194), powerIntervalFromScaled (137619820892097991/1000000000000000000:ℚ) (540005813868,542382745870)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11682414680431,11690986742685), powerIntervalFromScaled (2308513519/2141456000:ℚ) (11726308766017,11735120625995)⟩,⟨powerIntervalFromScaled (76327592403361/1562500000000000:ℚ) (117598017084,118386879707), powerIntervalFromScaled (13133060325507063/200000000000000000:ℚ) (181750468694,182849847480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8346753796060,8353838312130), powerIntervalFromScaled (47496202583/51394944000:ℚ) (8453235847172,8459907239472)⟩,⟨powerIntervalFromScaled (2352318736190319/6250000000000000:ℚ) (2373750609523,2378892989395), powerIntervalFromScaled (79846278012927063/200000000000000000:ℚ) (2588946734634,2594216523783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13391050360231,13409507440508), powerIntervalFromScaled (19755476829/17131648000:ℚ) (13527058025535,13546348263860)⟩,⟨powerIntervalFromScaled (21039653270492937/200000000000000000:ℚ) (363656937089,365475006660), powerIntervalFromScaled (826706904052181/6250000000000000:ℚ) (509414536413,511701717356)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (2308513519/2141456000:ℚ) (11726308766017,11735120625995), powerIntervalFromScaled (693778087/642436800:ℚ) (11770289826293,11779342740728)⟩,⟨powerIntervalFromScaled (3424714267830887/62500000000000000:ℚ) (139255515062,140154004684), powerIntervalFromScaled (72285210198066857/1000000000000000000:ℚ) (209346269230,210567776988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47496202583/51394944000:ℚ) (8453235847172,8459907239472), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8560434280321,8566683433413)⟩,⟨powerIntervalFromScaled (23503834938549637/62500000000000000:ℚ) (2370877125920,2376017611450), powerIntervalFromScaled (399592502082566857/1000000000000000000:ℚ) (2592393817572,2597665422216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19755476829/17131648000:ℚ) (13527058025535,13546348263860), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13663791999433,13683926387195)⟩,⟨powerIntervalFromScaled (107789715753733143/1000000000000000000:ℚ) (376917131235,378781080146), powerIntervalFromScaled (8478933522587863/62500000000000000:ℚ) (528743210768,531087411978)⟩⟩])

private theorem secondRLRLRLChecked : secondRLRLRL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11770289826293,11779342740728), powerIntervalFromScaled (6950021183/6424368000:ℚ) (11814357879691,11823653107142)⟩,⟨powerIntervalFromScaled (61305648124192137/1000000000000000000:ℚ) (164273214746,165292021496), powerIntervalFromScaled (79471496832368669/1000000000000000000:ℚ) (240681761912,242035301488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8560434280321,8566683433413), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8668349646703,8674167396260)⟩,⟨powerIntervalFromScaled (376254219212392137/1000000000000000000:ℚ) (2372666759800,2377808425760), powerIntervalFromScaled (400457051429568669/1000000000000000000:ℚ) (2600652554581,2605928480845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13663791999433,13683926387195), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13801252695525,13822242265371)⟩,⟨powerIntervalFromScaled (109878720481631331/1000000000000000000:ℚ) (387716554930,389617347425), powerIntervalFromScaled (138553267698707863/1000000000000000000:ℚ) (545404885889,547797382233)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (47/128:ℚ) (1183617021406,1195535077913)⟩ ![
    ⟨⟨powerIntervalFromScaled (6950021183/6424368000:ℚ) (11814357879691,11823653107142), powerIntervalFromScaled (13912282679/12848736000:ℚ) (11836424534563,11845841391050)⟩,⟨powerIntervalFromScaled (14120966123658207/200000000000000000:ℚ) (202223573838,203414116826), powerIntervalFromScaled (81073507232071097/1000000000000000000:ℚ) (247855879560,249238748778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8668349646703,8674167396260), powerIntervalFromScaled (96401566741/102789888000:ℚ) (8722576351330,8728174947281)⟩,⟨powerIntervalFromScaled (76474294999038207/200000000000000000:ℚ) (2429655379754,2434833580274), powerIntervalFromScaled (395674330530871097/1000000000000000000:ℚ) (2555070643538,2560322221892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13801252695525,13822242265371), powerIntervalFromScaled (39980674183/34263296000:ℚ) (13870255693173,13891677004156)⟩,⟨powerIntervalFromScaled (117615974351328903/1000000000000000000:ℚ) (428555450822,430591564571), powerIntervalFromScaled (26795746138461793/200000000000000000:ℚ) (519111106464,521427028409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1183617021406,1195535077913), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (13912282679/12848736000:ℚ) (11836424534563,11845841391050), powerIntervalFromScaled (290094229/267682000:ℚ) (11858512944615,11868051745461)⟩,⟨powerIntervalFromScaled (37180066670416607/500000000000000000:ℚ) (218249593166,219509293005), powerIntervalFromScaled (85020570865616389/1000000000000000000:ℚ) (265816854851,267271796300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96401566741/102789888000:ℚ) (8722576351330,8728174947281), powerIntervalFromScaled (355453673/377904000:ℚ) (8776982494687,8782359627716)⟩,⟨powerIntervalFromScaled (191464672557666607/500000000000000000:ℚ) (2434874056555,2440055501376), powerIntervalFromScaled (396405389188916389/1000000000000000000:ℚ) (2562021289052,2567276658716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39980674183/34263296000:ℚ) (13870255693173,13891677004156), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13939440525690,13961296351375)⟩,⟨powerIntervalFromScaled (118362544995383611/1000000000000000000:ℚ) (432564850109,434613922898), powerIntervalFromScaled (67482163625283393/500000000000000000:ℚ) (524740923047,527073406222)⟩⟩]))

private theorem secondRLRLRRChecked : secondRLRLRR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split secondRLRLRL secondRLRLRR

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLRLChecked secondRLRLRRChecked

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (49/128:ℚ) (1293482076322,1305962041173)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11858512944615,11868051745461), powerIntervalFromScaled (2787352661/2569747200:ℚ) (11880623112143,11890284172898)⟩,⟨powerIntervalFromScaled (15651732248100919/200000000000000000:ℚ) (235295565151,236626872716), powerIntervalFromScaled (89110738959538037/1000000000000000000:ℚ) (284848560231,286377870901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8776982494687,8782359627716), powerIntervalFromScaled (96965231371/102789888000:ℚ) (8831568144882,8836721499626)⟩,⟨powerIntervalFromScaled (76722985713540919/200000000000000000:ℚ) (2441292359324,2446477771128), powerIntervalFromScaled (397263783952338037/1000000000000000000:ℚ) (2570190321815,2575450111088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13939440525690,13961296351375), powerIntervalFromScaled (40168562393/34263296000:ℚ) (14008807244296,14031100363365)⟩,⟨powerIntervalFromScaled (118982019147961963/1000000000000000000:ℚ) (435900758447,437960570664), powerIntervalFromScaled (27164591561239081/200000000000000000:ℚ) (529661334659,532008217524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1293482076322,1305962041173), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2787352661/2569747200:ℚ) (11880623112143,11890284172898), powerIntervalFromScaled (6974501809/6424368000:ℚ) (11902755039440,11912538675882)⟩,⟨powerIntervalFromScaled (41150406338277809/500000000000000000:ℚ) (253397482112,254802791560), powerIntervalFromScaled (93344371220330241/1000000000000000000:ℚ) (304986524472,306592436792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96965231371/102789888000:ℚ) (8831568144882,8836721499626), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8886333369855,8891260624913)⟩,⟨powerIntervalFromScaled (192214308886727809/500000000000000000:ℚ) (2448916988131,2454107079503), powerIntervalFromScaled (398249867946430241/1000000000000000000:ℚ) (2579584807559,2584849631115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40168562393/34263296000:ℚ) (14008807244296,14031100363365), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14078355900104,14101089096342)⟩,⟨powerIntervalFromScaled (119474041994969759/1000000000000000000:ℚ) (438556179205,440624512564), powerIntervalFromScaled (68277114684722191/500000000000000000:ℚ) (533863499714,536222625667)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (51/128:ℚ) (1408533692023,1421554903302)⟩ ![
    ⟨⟨powerIntervalFromScaled (6974501809/6424368000:ℚ) (11902755039440,11912538675882), powerIntervalFromScaled (273749881/251936000:ℚ) (11924908728800,11934815256932)⟩,⟨powerIntervalFromScaled (86486978846928609/1000000000000000000:ℚ) (272591550654,274073193838), powerIntervalFromScaled (48860910473231619/500000000000000000:ℚ) (326266490375,327951166953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8886333369855,8891260624913), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8941278237371,8945977065322)⟩,⟨powerIntervalFromScaled (385370798007928609/1000000000000000000:ℚ) (2457755149603,2462950620619), powerIntervalFromScaled (199681993952481619/500000000000000000:ℚ) (2590212308897,2595482765395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14078355900104,14101089096342), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14148086544122,14171262606414)⟩,⟨powerIntervalFromScaled (59919132559968381/500000000000000000:ℚ) (440525198195,442599834380), powerIntervalFromScaled (137157756101271391/1000000000000000000:ℚ) (537339601058,539708816956)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1408533692023,1421554903302), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (273749881/251936000:ℚ) (11924908728800,11934815256932), powerIntervalFromScaled (3493371061/3212184000:ℚ) (11947084182512,11957113918567)⟩,⟨powerIntervalFromScaled (90817544059041687/1000000000000000000:ℚ) (292914176758,294474417734), powerIntervalFromScaled (20448687053568593/200000000000000000:ℚ) (348724399569,350489928014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8941278237371,8945977065322), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8996402815028,9000870882440)⟩,⟨powerIntervalFromScaled (386441847671741687/1000000000000000000:ℚ) (2467814561639,2473016097436), powerIntervalFromScaled (80121296882148593/200000000000000000:ℚ) (2602080888667,2607357558339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14148086544122,14171262606414), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14217999227254,14241620949571)⟩,⟨powerIntervalFromScaled (24014869252871407/200000000000000000:ℚ) (441802980716,443881699968), powerIntervalFromScaled (137633159041358313/1000000000000000000:ℚ) (540082840637,542459995261)⟩⟩]))

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (53/128:ℚ) (1528798918782,1542338529400)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (11947084182512,11957113918567), powerIntervalFromScaled (13985724557/12848736000:ℚ) (11969281402867,11979434663301)⟩,⟨powerIntervalFromScaled (95292885985936087/1000000000000000000:ℚ) (314401952642,316042982277), powerIntervalFromScaled (534547776853543/5000000000000000:ℚ) (372396378995,374244766827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8996402815028,9000870882440), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9051707170250,9055942137697)⟩,⟨powerIntervalFromScaled (387642138546336087/1000000000000000000:ℚ) (2479103457369,2484311725690), powerIntervalFromScaled (2009888460595543/5000000000000000:ℚ) (2615199112547,2620482554767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14217999227254,14241620949571), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14288094000298,14312164181690)⟩,⟨powerIntervalFromScaled (600909745517457/5000000000000000:ℚ) (442385771452,444466351118), powerIntervalFromScaled (137980065852963913/1000000000000000000:ℚ) (542087436556,544470379025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1528798918782,1542338529400), powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799)⟩ ![
    ⟨⟨powerIntervalFromScaled (13985724557/12848736000:ℚ) (11969281402867,11979434663301), powerIntervalFromScaled (466598829/428291200:ℚ) (11991500392150,12001777493650)⟩,⟨powerIntervalFromScaled (49956687953563679/500000000000000000:ℚ) (337091645165,338815575839), powerIntervalFromScaled (111720516711306431/1000000000000000000:ℚ) (397318728879,399251898514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9051707170250,9055942137697), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9107191370296,9111190892367)⟩,⟨powerIntervalFromScaled (194486018017713679/500000000000000000:ℚ) (2491630588356,2496846237082), powerIntervalFromScaled (403477939973006431/1000000000000000000:ℚ) (2629576051028,2634866801869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14288094000298,14312164181690), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14358370913951,14382892358538)⟩,⟨powerIntervalFromScaled (120160743031793569/1000000000000000000:ℚ) (442270897175,444351110225), powerIntervalFromScaled (69099055290836321/500000000000000000:ℚ) (543348622457,545735200597)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799), powerIntervalFromScaled (55/128:ℚ) (1654303898790,1668336940406)⟩ ![
    ⟨⟨powerIntervalFromScaled (466598829/428291200:ℚ) (11991500392150,12001777493650), powerIntervalFromScaled (14010205183/12848736000:ℚ) (12013741152648,12024142412123)⟩,⟨powerIntervalFromScaled (52339689468367449/500000000000000000:ℚ) (361020185552,362829045957), powerIntervalFromScaled (58338324608822107/500000000000000000:ℚ) (423527911995,425547695822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9107191370296,9111190892367), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9162855482255,9166617207572)⟩,⟨powerIntervalFromScaled (195215949695917449/500000000000000000:ℚ) (2505405227056,2510628881715), powerIntervalFromScaled (202553775701522107/500000000000000000:ℚ) (2645221280704,2650519850470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14358370913951,14382892358538), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14428830018805,14453805535766)⟩,⟨powerIntervalFromScaled (60005201481227893/500000000000000000:ℚ) (441456772278,443534385796), powerIntervalFromScaled (69143466713782551/500000000000000000:ℚ) (543862649185,546250707863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1654303898790,1668336940406), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (14010205183/12848736000:ℚ) (12013741152648,12024142412123), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12036003686644,12046529421233)⟩,⟨powerIntervalFromScaled (10959125423934951/100000000000000000:ℚ) (386224660278,388120390316), powerIntervalFromScaled (12177827747960909/100000000000000000:ℚ) (451060544070,453168679607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9162855482255,9166617207572), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9218699573048,9222221144278)⟩,⟨powerIntervalFromScaled (39202208193484951/100000000000000000:ℚ) (2520437168603,2525669429859), powerIntervalFromScaled (40686684451890909/100000000000000000:ℚ) (2662144884943,2667451755696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14428830018805,14453805535766), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14499471365350,14524903768917)⟩,⟨powerIntervalFromScaled (11973060913609091/100000000000000000:ℚ) (439942907152,442015680811), powerIntervalFromScaled (13824618052905049/100000000000000000:ℚ) (543626788728,546014168154)⟩⟩]))

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (57/128:ℚ) (1785073929270,1799573372073)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12036003686644,12046529421233), powerIntervalFromScaled (4678228603/4282912000:ℚ) (12058287996420,12068938523486)⟩,⟨powerIntervalFromScaled (114649355234681447/1000000000000000000:ℚ) (412742302953,414726748725), powerIntervalFromScaled (127025720930900137/1000000000000000000:ℚ) (479953385195,482151510335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9218699573048,9222221144278), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9274723709434,9278002763298)⟩,⟨powerIntervalFromScaled (393742931253481447/1000000000000000000:ℚ) (2536736731874,2541978173000), powerIntervalFromScaled (408756132290500137/1000000000000000000:ℚ) (2680357453950,2685673077009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14499471365350,14524903768917), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14570295003973,14596187113419)⟩,⟨powerIntervalFromScaled (119321046939699863/1000000000000000000:ℚ) (437729919469,439795604000), powerIntervalFromScaled (138075503758618553/1000000000000000000:ℚ) (542639340453,545023874462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1785073929270,1799573372073), powerIntervalFromScaled (29/64:ℚ) (1852441026824,1867162905254)⟩ ![
    ⟨⟨powerIntervalFromScaled (4678228603/4282912000:ℚ) (12058287996420,12068938523486), powerIntervalFromScaled (7023463061/6424368000:ℚ) (12080594084256,12091369721389)⟩,⟨powerIntervalFromScaled (11985402979094863/100000000000000000:ℚ) (440610487065,442685395959), powerIntervalFromScaled (66209647010294163/500000000000000000:ℚ) (510243332111,512532980448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9274723709434,9278002763298), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9330927958002,9333962125292)⟩,⟨powerIntervalFromScaled (39559478940064863/100000000000000000:ℚ) (2554314759917,2559565924251), powerIntervalFromScaled (205387861359594163/500000000000000000:ℚ) (2699870084233,2705194877666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14570295003973,14596187113419), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14641300984959,14667655624593)⟩,⟨powerIntervalFromScaled (59390703367355837/500000000000000000:ℚ) (434819548485,436875884154), powerIntervalFromScaled (13777456052945137/100000000000000000:ℚ) (540899639669,543279153980)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1852441026824,1867162905254), powerIntervalFromScaled (59/128:ℚ) (1921133519091,1936070327854)⟩ ![
    ⟨⟨powerIntervalFromScaled (7023463061/6424368000:ℚ) (12080594084256,12091369721389), powerIntervalFromScaled (2811833287/2569747200:ℚ) (12102921952431,12113823017445)⟩,⟨powerIntervalFromScaled (15650702551176957/125000000000000000:ℚ) (469866719497,472033735358), powerIntervalFromScaled (68979653188083863/500000000000000000:ℚ) (541967411278,544350007515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9330927958002,9333962125292), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9387312385180,9390099290771)⟩,⟨powerIntervalFromScaled (49697249134601957/125000000000000000:ℚ) (2573182619726,2578444018103), powerIntervalFromScaled (206462959500783863/500000000000000000:ℚ) (2720694377510,2726028723606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14641300984959,14667655624593), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14712489358492,14739309357645)⟩,⟨powerIntervalFromScaled (59055691847066137/500000000000000000:ℚ) (431214672490,433259387574), powerIntervalFromScaled (17167876701323043/125000000000000000:ℚ) (538408068578,540780379046)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1921133519091,1936070327854), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (2811833287/2569747200:ℚ) (12102921952431,12113823017445), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12125271603220,12136298414158)⟩,⟨powerIntervalFromScaled (130704464398572979/1000000000000000000:ℚ) (500548634688,502809293090), powerIntervalFromScaled (8977878934914103/62500000000000000:ℚ) (575162772614,577639628052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9387312385180,9390099290771), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9443877057231,9446414320094)⟩,⟨powerIntervalFromScaled (399692873804972979/1000000000000000000:ℚ) (2593352201414,2598624309589), powerIntervalFromScaled (25950438730232853/62500000000000000:ℚ) (2742842439070,2748186681802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14712489358492,14739309357645), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14783860174654,14811148367675)⟩,⟨powerIntervalFromScaled (7331917352967147/62500000000000000:ℚ) (426919329573,428950138869), powerIntervalFromScaled (136780530953127021/1000000000000000000:ℚ) (535166069691,537528980552)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (61/128:ℚ) (2062506439768,2077849626515)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12125271603220,12136298414158), powerIntervalFromScaled (14083647061/12848736000:ℚ) (12147643038899,12158795914028)⟩,⟨powerIntervalFromScaled (8521930877553651/62500000000000000:ℚ) (532693989385,535049712977), powerIntervalFromScaled (29895972842094007/200000000000000000:ℚ) (609866683855,612438991962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9443877057231,9446414320094), powerIntervalFromScaled (100347219151/102789888000:ℚ) (9500622040255,9502907273469)⟩,⟨powerIntervalFromScaled (25121234881047401/62500000000000000:ℚ) (2614835916787,2620119172835), powerIntervalFromScaled (83523863761874007/200000000000000000:ℚ) (2766326875621,2771681318088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14783860174654,14811148367675), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14855413483428,14883172709672)⟩,⟨powerIntervalFromScaled (23275798586585993/200000000000000000:ℚ) (421938741928,423953345289), powerIntervalFromScaled (8505424095221349/62500000000000000:ℚ) (531176161829,533527463950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2062506439768,2077849626515), powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246)⟩ ![
    ⟨⟨powerIntervalFromScaled (14083647061/12848736000:ℚ) (12147643038899,12158795914028), powerIntervalFromScaled (7047943687/6424368000:ℚ) (12170036261741,12181315519553)⟩,⟨powerIntervalFromScaled (17768154593862199/125000000000000000:ℚ) (566340657897,568792751839), powerIntervalFromScaled (77730503097982587/500000000000000000:ℚ) (646116525433,648785357484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100347219151/102789888000:ℚ) (9500622040255,9502907273469), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9557547400191,9559578210957)⟩,⟨powerIntervalFromScaled (50539870951312199/125000000000000000:ℚ) (2637646697362,2642941499070), powerIntervalFromScaled (210081553030182587/500000000000000000:ℚ) (2791160792645,2796525694507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14855413483428,14883172709672), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14927149334696,14955382438516)⟩,⟨powerIntervalFromScaled (57658019128467413/500000000000000000:ℚ) (416279343961,418275424877), powerIntervalFromScaled (16907681893175301/125000000000000000:ℚ) (526441958840,528779427975)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (7047943687/6424368000:ℚ) (12170036261741,12181315519553), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (18228929099151531/125000000000000000:ℚ) (588086627960,590599389658), powerIntervalFromScaled (42526994189848929/250000000000000000:ℚ) (737664632819,740563932198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9557547400191,9559578210957), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (50141013846464031/125000000000000000:ℚ) (2607068750351,2612348006812), powerIntervalFromScaled (107839215728598929/250000000000000000:ℚ) (2901281562891,2906688877139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14927149334696,14955382438516), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (26400832634026071/250000000000000000:ℚ) (365719559927,367544813317), powerIntervalFromScaled (17695286127960969/125000000000000000:ℚ) (562925795529,565368249301)⟩⟩])

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (2357474771/2141456000:ℚ) (12259827070143,12271615048111)⟩,⟨powerIntervalFromScaled (39539535554007217/250000000000000000:ℚ) (662681051325,665392958226), powerIntervalFromScaled (9155530832632879/50000000000000000:ℚ) (822123166156,825219801104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9787053922221,9788042998062)⟩,⟨powerIntervalFromScaled (101628836805232217/250000000000000000:ℚ) (2658760875238,2664066099131), powerIntervalFromScaled (21870273653867879/50000000000000000:ℚ) (2961351597506,2966779379495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15215919158863,15246076316177)⟩,⟨powerIntervalFromScaled (5125873096087121/50000000000000000:ℚ) (350100761805,351871172853), powerIntervalFromScaled (34821996147642783/250000000000000000:ℚ) (549666590228,552071315133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (2357474771/2141456000:ℚ) (12259827070143,12271615048111), powerIntervalFromScaled (208372489/188952000:ℚ) (12304853256296,12316897511146)⟩,⟨powerIntervalFromScaled (34216310856532489/200000000000000000:ℚ) (743886328940,746800643532), powerIntervalFromScaled (196708293248898897/1000000000000000000:ℚ) (913524409333,916819871405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9787053922221,9788042998062), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902891147371,9903344847028)⟩,⟨powerIntervalFromScaled (82487364138892489/200000000000000000:ℚ) (2715953037039,2721285229318), powerIntervalFromScaled (443985608041098897/1000000000000000000:ℚ) (3027146675273,3032594772224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15215919158863,15246076316177), powerIntervalFromScaled (616963241/503872000:ℚ) (15361400615546,15392536995043)⟩,⟨powerIntervalFromScaled (98900915623101103/1000000000000000000:ℚ) (332076540086,333782351336), powerIntervalFromScaled (27296478821407511/200000000000000000:ℚ) (533450235693,535808159812)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (208372489/188952000:ℚ) (12304853256296,12316897511146), powerIntervalFromScaled (592428771/535364000:ℚ) (12395167282981,12407727934180)⟩,⟨powerIntervalFromScaled (45014536954396111/250000000000000000:ℚ) (802033282557,805084217284), powerIntervalFromScaled (7194021932362717/31250000000000000:ℚ) (1151425284877,1155176571835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902891147371,9903344847028), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136089820224,10136736122292)⟩,⟨powerIntervalFromScaled (101789332251596111/250000000000000000:ℚ) (2664942540081,2670250767449), powerIntervalFromScaled (7350076761376671/15625000000000000:ℚ) (3295925888682,3301435094654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15361400615546,15392536995043), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15654558587776,15687688000183)⟩,⟨powerIntervalFromScaled (2357688565293533/31250000000000000:ℚ) (222956239316,224235905749), powerIntervalFromScaled (36984464695678889/250000000000000000:ℚ) (600630405693,603177607728)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12395167282981,12407727934180), powerIntervalFromScaled (3566812939/3212184000:ℚ) (12485830302488,12498912485423)⟩,⟨powerIntervalFromScaled (208892294538902381/1000000000000000000:ℚ) (998001305035,1001468218808), powerIntervalFromScaled (408782258000753/1562500000000000:ℚ) (1389917423582,1394050770357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136089820224,10136736122292), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10371692953129,10373478562981)⟩,⟨powerIntervalFromScaled (421435686783102381/1000000000000000000:ℚ) (2803611125718,2808981145966), powerIntervalFromScaled (3047052446226137/6250000000000000:ℚ) (3474001961101,3479533303148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15654558587776,15687688000183), powerIntervalFromScaled (10676263307/8565824000:ℚ) (15950645913353,15985814738724)⟩,⟨powerIntervalFromScaled (401990533493863/6250000000000000:ℚ) (176290966183,177365461032), powerIntervalFromScaled (139797930791197619/1000000000000000000:ℚ) (552630762052,555043962945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (3566812939/3212184000:ℚ) (12485830302488,12498912485423), powerIntervalFromScaled (894763313/803046000:ℚ) (12576842458811,12590451323167)⟩,⟨powerIntervalFromScaled (240150536851854883/1000000000000000000:ℚ) (1225346252336,1229223272324), powerIntervalFromScaled (295453899143749031/1000000000000000000:ℚ) (1662343342815,1666837846993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10371692953129,10373478562981), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10610157965658,10613122554993)⟩,⟨powerIntervalFromScaled (437883413669254883/1000000000000000000:ℚ) (2966114923393,2971544249415), powerIntervalFromScaled (506867634079649031/1000000000000000000:ℚ) (3678695840294,3684235691801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (15950645913353,15985814738724), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16249665700815,16286920631719)⟩,⟨powerIntervalFromScaled (51027661942750969/1000000000000000000:ℚ) (125394948713,126223920397), powerIntervalFromScaled (129496394003345117/1000000000000000000:ℚ) (493754759974,495994934168)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12576842458811,12590451323167), powerIntervalFromScaled (239419571/214145600:ℚ) (12668203895510,12682344605234)⟩,⟨powerIntervalFromScaled (273850214617157401/1000000000000000000:ℚ) (1486582682821,1490852651533), powerIntervalFromScaled (165861810231115531/500000000000000000:ℚ) (1971185642220,1976008413781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10610157965658,10613122554993), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10851488542603,10855672145738)⟩,⟨powerIntervalFromScaled (456517460566757401/1000000000000000000:ℚ) (3153726936459,3159208101723), powerIntervalFromScaled (264196034888765531/500000000000000000:ℚ) (3910887256095,3916416052691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16249665700815,16286920631719), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16551621034723,16591009074131)⟩,⟨powerIntervalFromScaled (17779351869084469/500000000000000000:ℚ) (73693612371,74240150106), powerIntervalFromScaled (117016232272542599/1000000000000000000:ℚ) (425343263338,427368953935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (239419571/214145600:ℚ) (12668203895510,12682344605234), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12759914755714,12774592488974)⟩,⟨powerIntervalFromScaled (310007889794389217/1000000000000000000:ℚ) (1784243943665,1788877531429), powerIntervalFromScaled (9261107793494279/25000000000000000:ℚ) (2318944477834,2324049816678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10851488542603,10855672145738), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11095688334334,11101131345244)⟩,⟨powerIntervalFromScaled (477354004167389217/1000000000000000000:ℚ) (3367830864127,3373350708526), powerIntervalFromScaled (13802896175761779/25000000000000000:ℚ) (4172019701405,4177511329209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16551621034723,16591009074131), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16856514976051,16898083435255)⟩,⟨powerIntervalFromScaled (447435054538221/25000000000000000:ℚ) (26830844102,27070957143), powerIntervalFromScaled (102341204833710783/1000000000000000000:ℚ) (349215270416,350982541151)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12759914755714,12774592488974), powerIntervalFromScaled (151167271/133841000:ℚ) (12944385317013,12960152688556)⟩,⟨powerIntervalFromScaled (169671831018628051/500000000000000000:ℚ) (2038184029227,2043067962772), powerIntervalFromScaled (116124931313323721/250000000000000000:ℚ) (3235214884027,3240713271490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11095688334334,11101131345244), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11592709995571,11600794428116)⟩,⟨powerIntervalFromScaled (237639744040628051/500000000000000000:ℚ) (3346312981476,3351829886796), powerIntervalFromScaled (157730591847823721/250000000000000000:ℚ) (5077207876354,5082389059475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16856514976051,16898083435255), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58380697801721949/500000000000000000:ℚ) (423980718220,426001976480)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12944385317013,12960152688556), powerIntervalFromScaled (365249513/321218400:ℚ) (13130255279219,13147133171461)⟩,⟨powerIntervalFromScaled (212008748927505069/500000000000000000:ℚ) (2828924848977,2834305019556), powerIntervalFromScaled (139845740325293507/250000000000000000:ℚ) (4253085909586,4258560922152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11592709995571,11600794428116), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12101251489188,12112143163528)⟩,⟨powerIntervalFromScaled (263758249324155069/500000000000000000:ℚ) (3901353602664,3906883270189), powerIntervalFromScaled (173637623361343507/250000000000000000:ℚ) (5848383144102,5853105750523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18105537230615,18156306577339)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26577103020418507/250000000000000000:ℚ) (369318803153,371156550179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13130255279219,13147133171461), powerIntervalFromScaled (919243939/803046000:ℚ) (13317525772110,13335535179924)⟩,⟨powerIntervalFromScaled (518761804432840637/1000000000000000000:ℚ) (3806439504168,3811975916596), powerIntervalFromScaled (664327658109855777/1000000000000000000:ℚ) (5477727402673,5482690850780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12101251489188,12112143163528), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12621340845689,12635208358063)⟩,⟨powerIntervalFromScaled (588794486618940637/1000000000000000000:ℚ) (4586232444681,4591615233390), powerIntervalFromScaled (767228037112955777/1000000000000000000:ℚ) (6770855607823,6774829848881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18105537230615,18156306577339), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18747757916709,18803419443648)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (166799462970255777/1000000000000000000:ℚ) (716647072439,719495059489)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13317525772110,13335535179924), powerIntervalFromScaled (616909397/535364000:ℚ) (13506197918823,13525359948954)⟩,⟨powerIntervalFromScaled (311841690607807219/500000000000000000:ℚ) (4991707841112,4996929472258), powerIntervalFromScaled (389712450941336723/500000000000000000:ℚ) (6929859149886,6933684533287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12621340845689,12635208358063), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13153005605300,13170020285540)⟩,⟨powerIntervalFromScaled (329608673778507219/500000000000000000:ℚ) (5415826868376,5420826929085), powerIntervalFromScaled (424521697262386723/500000000000000000:ℚ) (7859705067667,7862553934659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18747757916709,18803419443648), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19401816200981,19462567561785)⟩,⟨powerIntervalFromScaled (14981309966257219/500000000000000000:ℚ) (57277670208,57724346826), powerIntervalFromScaled (118200843711386723/500000000000000000:ℚ) (1197299300802,1201129429461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13506197918823,13525359948954), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (738882084953656061/1000000000000000000:ℚ) (6405931298353,6410225728733), powerIntervalFromScaled (452380104058962769/500000000000000000:ℚ) (8630390007056,8632303088813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13153005605300,13170020285540), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (738882084953656061/1000000000000000000:ℚ) (6405931298353,6410225728733), powerIntervalFromScaled (470039719735112769/500000000000000000:ℚ) (9130747335177,9131996860545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19401816200981,19462567561785), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (157599189951062769/500000000000000000:ℚ) (1828382199094,1833063006151)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T21Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T21Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T21Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T21Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T21Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T21Pack4Fast.wy smallRowParametersB2T21Pack4Fast.wz smallRowParametersB2T21Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9548501273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4582557273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-17381/50000:ℚ)):ℝ)*|t|^p) :=
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB2T21Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h

#print axioms solution
