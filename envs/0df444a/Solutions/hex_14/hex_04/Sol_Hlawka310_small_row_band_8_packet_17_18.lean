-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_17_18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:47:42.217157+00:00
-- url     : https://prove2.me/submissions/662b9188-4795-4dc3-a6c9-5171ca254d39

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

def smallRowParametersB8T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6236032273129/8000000000000:ℚ),(5452864273129/8000000000000:ℚ),(-24253/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (409375663/1284873600:ℚ) (816851171972,826247808014)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (816851171972,826247808014), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1151883521644,1163307079646)⟩,⟨powerIntervalFromScaled (95313182070436771/125000000000000000:ℚ) (6733268967593,6737094142268), powerIntervalFromScaled (430766182598665701/500000000000000000:ℚ) (8045993351334,8048505569966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479)⟩,⟨powerIntervalFromScaled (87390524885024271/125000000000000000:ℚ) (5932653499163,5937102940526), powerIntervalFromScaled (402727081551815701/500000000000000000:ℚ) (7293572329030,7296878253680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897)⟩,⟨powerIntervalFromScaled (92434005767299271/125000000000000000:ℚ) (6438639784663,6442711497035), powerIntervalFromScaled (422297590631815701/500000000000000000:ℚ) (7816299062812,7819064739971)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1151883521644,1163307079646), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1343033424642,1355402118131)⟩,⟨powerIntervalFromScaled (161229190999307449/200000000000000000:ℚ) (7302712011104,7306008940488), powerIntervalFromScaled (53479070015886151/62500000000000000:ℚ) (7966187783855,7968789144854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837)⟩,⟨powerIntervalFromScaled (147898664385187449/200000000000000000:ℚ) (6438910013383,6442981508365), powerIntervalFromScaled (49534430904823651/62500000000000000:ℚ) (7123761058427,7127231100553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897), powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584)⟩,⟨powerIntervalFromScaled (155951330950247449/200000000000000000:ℚ) (6956632147737,6960258045126), powerIntervalFromScaled (52046468346392401/62500000000000000:ℚ) (7656821415134,7659757391311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1343033424642,1355402118131), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1550226680279,1563478928918)⟩,⟨powerIntervalFromScaled (203271608763121751/250000000000000000:ℚ) (7394605774799,7397811353990), powerIntervalFromScaled (6732560727193101/7812500000000000:ℚ) (8049200557781,8051709170175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837), powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508)⟩,⟨powerIntervalFromScaled (185829968673371751/250000000000000000:ℚ) (6487569898445,6491601983588), powerIntervalFromScaled (12427429249645577/15625000000000000:ℚ) (7160563138935,7163998101114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972)⟩,⟨powerIntervalFromScaled (195774030061771751/250000000000000000:ℚ) (7000134585387,7003720463785), powerIntervalFromScaled (13054504721914327/15625000000000000:ℚ) (7693663820236,7696560873690)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1550226680279,1563478928918), powerIntervalFromScaled (90542764111/205579776000:ℚ) (1659902804114,1673570164918)⟩,⟨powerIntervalFromScaled (165483358148438207/200000000000000000:ℚ) (7585482253476,7588492873015), powerIntervalFromScaled (213190427435780681/250000000000000000:ℚ) (7926788579293,7929433526879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2370564584509,2386197299760)⟩,⟨powerIntervalFromScaled (151230815451598207/200000000000000000:ℚ) (6651612623304,6655508013895), powerIntervalFromScaled (195801682762955681/250000000000000000:ℚ) (7001576945038,7005161489917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834)⟩,⟨powerIntervalFromScaled (159106649910118207/200000000000000000:ℚ) (7162897971642,7166330699077), powerIntervalFromScaled (205719203678130681/250000000000000000:ℚ) (7524845544861,7527918853305)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (90542764111/205579776000:ℚ) (1659902804114,1673570164918), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1773664348825,1787727198096)⟩,⟨powerIntervalFromScaled (827778256690819711/1000000000000000000:ℚ) (7590316629132,7593322220680), powerIntervalFromScaled (852916663056857037/1000000000000000000:ℚ) (7928889739545,7931532369736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2370564584509,2386197299760), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328)⟩,⟨powerIntervalFromScaled (755060817567619711/1000000000000000000:ℚ) (6637588796648,6641496102044), powerIntervalFromScaled (781850485017357037/1000000000000000000:ℚ) (6983898014648,6987498874970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476)⟩,⟨powerIntervalFromScaled (793939265452819711/1000000000000000000:ℚ) (7141972014141,7145424731484), powerIntervalFromScaled (821135362558657037/1000000000000000000:ℚ) (7501627053183,7504724180660)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1773664348825,1787727198096), powerIntervalFromScaled (96107799229/205579776000:ℚ) (1891534880555,1905972243703)⟩,⟨powerIntervalFromScaled (827141865109133409/1000000000000000000:ℚ) (7581805947699,7584820387821), powerIntervalFromScaled (852077346992051489/1000000000000000000:ℚ) (7917510744912,7920165915582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572)⟩,⟨powerIntervalFromScaled (753011761922233409/1000000000000000000:ℚ) (6611329550296,6615259051460), powerIntervalFromScaled (779540999423951489/1000000000000000000:ℚ) (6953825788807,6957454254462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493)⟩,⟨powerIntervalFromScaled (791284900330133409/1000000000000000000:ℚ) (7107168042843,7110653812400), powerIntervalFromScaled (818336740066351489/1000000000000000000:ℚ) (7464360791617,7467495933597)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (96107799229/205579776000:ℚ) (1891534880555,1905972243703), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2013537402871,2028326980191)⟩,⟨powerIntervalFromScaled (825510143836176779/1000000000000000000:ℚ) (7559998107872,7563035159070), powerIntervalFromScaled (850246560751016351/1000000000000000000:ℚ) (7892707771291,7895390195305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833)⟩,⟨powerIntervalFromScaled (750010049271976779/1000000000000000000:ℚ) (6572920881830,6576882578457), powerIntervalFromScaled (776281743430016351/1000000000000000000:ℚ) (6911455935015,6915122978031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511)⟩,⟨powerIntervalFromScaled (787572388504176779/1000000000000000000:ℚ) (7058579464790,7062110968158), powerIntervalFromScaled (814483426236216351/1000000000000000000:ℚ) (7413145942418,7416332891856)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2013537402871,2028326980191), powerIntervalFromScaled (101672834347/205579776000:ℚ) (2139694385918,2154812577185)⟩,⟨powerIntervalFromScaled (411442925060220491/500000000000000000:ℚ) (7524966071279,7528039255810), powerIntervalFromScaled (169485472559609509/200000000000000000:ℚ) (7854561970503,7857286090561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318)⟩,⟨powerIntervalFromScaled (373029513253570491/500000000000000000:ℚ) (6522472652496,6526476147023), powerIntervalFromScaled (154415284284949509/200000000000000000:ℚ) (6856907840900,6860624000443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2539685395191,2555629080981)⟩,⟨powerIntervalFromScaled (391402099870420491/500000000000000000:ℚ) (6996328404611,6999917799927), powerIntervalFromScaled (161915633200369509/200000000000000000:ℚ) (7348110213757,7351362219505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (101672834347/205579776000:ℚ) (2139694385918,2154812577185), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2270027793296,2285449721259)⟩,⟨powerIntervalFromScaled (51204498990540209/62500000000000000:ℚ) (7476807938937,7479930413471), powerIntervalFromScaled (843623086730327123/1000000000000000000:ℚ) (7803179571054,7805959435423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152)⟩,⟨powerIntervalFromScaled (46322641441208959/62500000000000000:ℚ) (6460118730473,6464173113060), powerIntervalFromScaled (766928990470027123/1000000000000000000:ℚ) (6790324776832,6794100045273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2539685395191,2555629080981), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602)⟩,⟨powerIntervalFromScaled (48561440763396459/62500000000000000:ℚ) (6920565969914,6924224749696), powerIntervalFromScaled (803623985803027123/1000000000000000000:ℚ) (7269410112697,7272739738590)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2270027793296,2285449721259), powerIntervalFromScaled (21447573893/41115955200:ℚ) (2404559106891,2420258639740)⟩,⟨powerIntervalFromScaled (50916987703370377/62500000000000000:ℚ) (7415647104745,7418831535839), powerIntervalFromScaled (838837360223828227/1000000000000000000:ℚ) (7738692056979,7741541196132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3197050192251,3213740993692)⟩,⟨powerIntervalFromScaled (45957722991170377/62500000000000000:ℚ) (6386017212036,6390130946530), powerIntervalFromScaled (760843680674928227/1000000000000000000:ℚ) (6711874136437,6715717846490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602), powerIntervalFromScaled (19313605097/34263296000:ℚ) (2849475438398,2865857392596)⟩,⟨powerIntervalFromScaled (48131995498020377/62500000000000000:ℚ) (6831472615087,6835211464650), powerIntervalFromScaled (796624212253728227/1000000000000000000:ℚ) (7177231314965,7180650299586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (21447573893/41115955200:ℚ) (2404559106891,2420258639740), powerIntervalFromScaled (404486717/755808000:ℚ) (2543309349868,2559259122747)⟩,⟨powerIntervalFromScaled (404544421775608089/500000000000000000:ℚ) (7341632489945,7344890930370), powerIntervalFromScaled (833074127648985881/1000000000000000000:ℚ) (7661256430121,7664187734297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3197050192251,3213740993692), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (364273504555508089/500000000000000000:ℚ) (6300350725322,6304531536224), powerIntervalFromScaled (753825019112985881/1000000000000000000:ℚ) (6621747760794,6625668473783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19313605097/34263296000:ℚ) (2849475438398,2865857392596), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054)⟩,⟨powerIntervalFromScaled (381097045660258089/500000000000000000:ℚ) (6729258610126,6733087266604), powerIntervalFromScaled (788582494498285881/1000000000000000000:ℚ) (7071789139001,7075308256167)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2543309349868,2559259122747), powerIntervalFromScaled (57792711071/102789888000:ℚ) (2833548549476,2849911877966)⟩,⟨powerIntervalFromScaled (787782805650931759/1000000000000000000:ℚ) (7061330557277,7064859483972), powerIntervalFromScaled (166586329784735327/200000000000000000:ℚ) (7659345169277,7662278487294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276)⟩,⟨powerIntervalFromScaled (704990569419931759/1000000000000000000:ℚ) (6005409448153,6009808268606), powerIntervalFromScaled (150494365972975327/200000000000000000:ℚ) (6604415614407,6608350934750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3350714421976,3367485522169)⟩,⟨powerIntervalFromScaled (736025441230631759/1000000000000000000:ℚ) (6394910780289,6399017456311), powerIntervalFromScaled (157219360564195327/200000000000000000:ℚ) (7039296440131,7042845960758)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (57792711071/102789888000:ℚ) (2833548549476,2849911877966), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3140905177068,3157558305360)⟩,⟨powerIntervalFromScaled (192721908561043289/250000000000000000:ℚ) (6841512499567,6845242409045), powerIntervalFromScaled (815490678265929659/1000000000000000000:ℚ) (7426522741845,7429696208529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697)⟩,⟨powerIntervalFromScaled (171507663877618289/250000000000000000:ℚ) (5771274672217,5775831802360), powerIntervalFromScaled (732745763945729659/1000000000000000000:ℚ) (6353386800875,6357526280430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3350714421976,3367485522169), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002)⟩,⟨powerIntervalFromScaled (178502199194993289/250000000000000000:ℚ) (6117797600850,6122115745248), powerIntervalFromScaled (763774091015929659/1000000000000000000:ℚ) (6749616634497,6753427580646)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3140905177068,3157558305360), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3807579761626,3824404798732)⟩,⟨powerIntervalFromScaled (71591813972415459/100000000000000000:ℚ) (6141676388042,6145977007986), powerIntervalFromScaled (801730249228574121/1000000000000000000:ℚ) (7244435337815,7247789340918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314)⟩,⟨powerIntervalFromScaled (62750334356595459/100000000000000000:ℚ) (5067332094269,5072280695983), powerIntervalFromScaled (716885465604874121/1000000000000000000:ℚ) (6153785199893,6158076882340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385)⟩,⟨powerIntervalFromScaled (64801185165885459/100000000000000000:ℚ) (5310716385581,5315544590956), powerIntervalFromScaled (744869664261174121/1000000000000000000:ℚ) (6507310356100,6511326303837)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3807579761626,3824404798732), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920)⟩,⟨powerIntervalFromScaled (1130404339112847/1953125000000000:ℚ) (4503607723576,4508769284951), powerIntervalFromScaled (373466011918812769/500000000000000000:ℚ) (6533608906709,6537603222507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (329229376545012769/500000000000000000:ℚ) (5436067020225,5440826924294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (339494097531562769/500000000000000000:ℚ) (5685056737297,5689668758394)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9318638029248,9321641268003)⟩,⟨powerIntervalFromScaled (1955258731997/10000000000000:ℚ) (924844166650,928011160990), powerIntervalFromScaled (647331390761168241/1000000000000000000:ℚ) (5302583599838,5307416091006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905)⟩,⟨powerIntervalFromScaled (205859753819/2000000000000:ℚ) (362726109147,364457708214), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286)⟩,⟨powerIntervalFromScaled (191630744857/5000000000000:ℚ) (85846448246,86434939231), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9318638029248,9321641268003), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14473923679635,14498494648168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55585004068388229/125000000000000000:ℚ) (3066207820039,3071416998227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43987269273913229/125000000000000000:ℚ) (2179472468950,2184245545174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (508113659957885881/1000000000000000000:ℚ) (3724607692253,3729893467916)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14473923679635,14498494648168), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17513782376727,17558862206786)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (381061344211002759/1000000000000000000:ℚ) (2447883351216,2452835161637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (445538790480802759/1000000000000000000:ℚ) (3074849289512,3080060701715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130)⟩,⟨powerIntervalFromScaled (76729793086858537/500000000000000000:ℚ) (649526366766,652081374648), powerIntervalFromScaled (669624516245402759/1000000000000000000:ℚ) (5571055275181,5575736990083)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17513782376727,17558862206786), powerIntervalFromScaled (69242860141/51394944000:ℚ) (19151863197399,19209036284776)⟩,⟨powerIntervalFromScaled (125441778863674001/1000000000000000000:ℚ) (484042596611,486151888953), powerIntervalFromScaled (390341737287597333/1000000000000000000:ℚ) (2535329653273,2540330321069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249)⟩,⟨powerIntervalFromScaled (189454724649274001/1000000000000000000:ℚ) (883254619314,886337753770), powerIntervalFromScaled (446649801934897333/1000000000000000000:ℚ) (3086040464355,3091254717907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203)⟩,⟨powerIntervalFromScaled (411847821847574001/1000000000000000000:ℚ) (2741640599791,2746739619702), powerIntervalFromScaled (704949410430297333/1000000000000000000:ℚ) (6004898015054,6009297195775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (69242860141/51394944000:ℚ) (19151863197399,19209036284776), powerIntervalFromScaled (720253777/513949440:ℚ) (20869498881299,20940047976780)⟩,⟨powerIntervalFromScaled (92590934111210057/500000000000000000:ℚ) (854347302573,857370496791), powerIntervalFromScaled (117482935626680251/250000000000000000:ℚ) (3323471971243,3328733093710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082)⟩,⟨powerIntervalFromScaled (120531143247060057/500000000000000000:ℚ) (1255169368049,1258915320736), powerIntervalFromScaled (129263717034230251/250000000000000000:ℚ) (3820598637544,3825880847239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219)⟩,⟨powerIntervalFromScaled (248655017174460057/500000000000000000:ℚ) (3609652524658,3614937887972), powerIntervalFromScaled (202952380062655251/250000000000000000:ℚ) (7377671977612,7380894514163)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20869498881299,20940047976780), powerIntervalFromScaled (146833272959/102789888000:ℚ) (21758327472779,21836058526698)⟩,⟨powerIntervalFromScaled (150443456677617077/500000000000000000:ℚ) (1734358038099,1738726565402), powerIntervalFromScaled (455331661831301391/1000000000000000000:ℚ) (3173931185239,3179165743622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647)⟩,⟨powerIntervalFromScaled (173817221657267077/500000000000000000:ℚ) (2141059175712,2145802915958), powerIntervalFromScaled (497477797926201391/1000000000000000000:ℚ) (3611428921853,3616714331104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25287963198788,25395810600194)⟩,⟨powerIntervalFromScaled (319968507461217077/500000000000000000:ℚ) (5214460182232,5219337958707), powerIntervalFromScaled (811306869180901391/1000000000000000000:ℚ) (7371009423444,7374238616544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (146833272959/102789888000:ℚ) (21758327472779,21836058526698), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22667255735761,22752504808396)⟩,⟨powerIntervalFromScaled (20687596547766933/62500000000000000:ℚ) (1993281161079,1997902646889), powerIntervalFromScaled (490810761694535531/1000000000000000000:ℚ) (3541045792179,3546328414896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616)⟩,⟨powerIntervalFromScaled (23300253590510683/62500000000000000:ℚ) (2370893861494,2375798946226), powerIntervalFromScaled (527721656516535531/1000000000000000000:ℚ) (3936114496301,3941387830908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25287963198788,25395810600194), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347)⟩,⟨powerIntervalFromScaled (42747819835323183/62500000000000000:ℚ) (5745944864495,5750518313936), powerIntervalFromScaled (861193097289635531/1000000000000000000:ℚ) (8041371858874,8043889270765)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22667255735761,22752504808396), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23596351707530,23689459846584)⟩,⟨powerIntervalFromScaled (9009930933133559/25000000000000000:ℚ) (2256681107893,2261510221949), powerIntervalFromScaled (262801152353439859/500000000000000000:ℚ) (3913076962825,3918352460608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703)⟩,⟨powerIntervalFromScaled (9925014363853559/25000000000000000:ℚ) (2598665445623,2603698785121), powerIntervalFromScaled (278509156759389859/500000000000000000:ℚ) (4258884264812,4264107432045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354)⟩,⟨powerIntervalFromScaled (18189432277791059/25000000000000000:ℚ) (6288121735167,6292311985514), powerIntervalFromScaled (455351266291939859/500000000000000000:ℚ) (8724527815732,8726237344535)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23596351707530,23689459846584), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24545682395473,24646995573958)⟩,⟨powerIntervalFromScaled (389062189855293181/1000000000000000000:ℚ) (2523215595922,2528209757451), powerIntervalFromScaled (279846498509317129/500000000000000000:ℚ) (4288748198543,4293964906776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703), powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941)⟩,⟨powerIntervalFromScaled (420210895145193181/1000000000000000000:ℚ) (2823227595782,2828359257980), powerIntervalFromScaled (292676554658467129/500000000000000000:ℚ) (4578559965197,4583698790149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586)⟩,⟨powerIntervalFromScaled (770762722240293181/1000000000000000000:ℚ) (6839895463501,6843626814309), powerIntervalFromScaled (479911465640717129/500000000000000000:ℚ) (9419371183272,9420180264668)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24545682395473,24646995573958), powerIntervalFromScaled (313144168831/205579776000:ℚ) (25027956424603,25133503385315)⟩,⟨powerIntervalFromScaled (450836958991928271/1000000000000000000:ℚ) (3128332205643,3133556672131), powerIntervalFromScaled (135975529973557311/250000000000000000:ℚ) (4113391017211,4118641312085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103)⟩,⟨powerIntervalFromScaled (476274303245228271/1000000000000000000:ℚ) (3389106379534,3394376083274), powerIntervalFromScaled (141646496343257311/250000000000000000:ℚ) (4366012905254,4371211522308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586), powerIntervalFromScaled (167698627981/102789888000:ℚ) (29068490122612,29211123803504)⟩,⟨powerIntervalFromScaled (847362940274028271/1000000000000000000:ℚ) (7853690966246,7856416035275), powerIntervalFromScaled (237916040428282311/250000000000000000:ℚ) (9302803746163,9303769171670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (313144168831/205579776000:ℚ) (25027956424603,25133503385315), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25515313811057,25625182867032)⟩,⟨powerIntervalFromScaled (465212458043456541/1000000000000000000:ℚ) (3274898323008,3280151898196), powerIntervalFromScaled (279900576601170263/500000000000000000:ℚ) (4289957186304,4295173626754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659)⟩,⟨powerIntervalFromScaled (487697457444756541/1000000000000000000:ℚ) (3508328554137,3513609199987), powerIntervalFromScaled (289721509432520263/500000000000000000:ℚ) (4511282904640,4516442219578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (29068490122612,29211123803504), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783)⟩,⟨powerIntervalFromScaled (869265827844356541/1000000000000000000:ℚ) (8151564308821,8153956862779), powerIntervalFromScaled (487636821588720263/500000000000000000:ℚ) (9641367513596,9641873146077)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25515313811057,25625182867032), powerIntervalFromScaled (318709203949/205579776000:ℚ) (26007762655950,26122042719229)⟩,⟨powerIntervalFromScaled (479400513793798077/1000000000000000000:ℚ) (3421605339234,3426878614071), powerIntervalFromScaled (575516346300653797/1000000000000000000:ℚ) (4466757458886,4471929543850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384)⟩,⟨powerIntervalFromScaled (498868519959098077/1000000000000000000:ℚ) (3626165429086,3631451171097), powerIntervalFromScaled (592050295616153797/1000000000000000000:ℚ) (4655174259660,4660288023836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30201143335694,30354656778129)⟩,⟨powerIntervalFromScaled (891057873236498077/1000000000000000000:ℚ) (8451367215837,8453409334587), powerIntervalFromScaled (998777752190653797/1000000000000000000:ℚ) (9982175879754,9982201450891)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (318709203949/205579776000:ℚ) (26007762655950,26122042719229), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26505311002098,26624091580177)⟩,⟨powerIntervalFromScaled (49339979206082663/100000000000000000:ℚ) (3568326137171,3573610076193), powerIntervalFromScaled (295523119890058497/500000000000000000:ℚ) (4643662629698,4648780275646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304)⟩,⟨powerIntervalFromScaled (50978600430592663/100000000000000000:ℚ) (3742503179231,3747788556770), powerIntervalFromScaled (302203097096408497/500000000000000000:ℚ) (4797567186793,4802629587943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30201143335694,30354656778129), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688)⟩,⟨powerIntervalFromScaled (91273786003522663/100000000000000000:ℚ) (8752985055479,8754659223667), powerIntervalFromScaled (511087577815608497/500000000000000000:ℚ) (10324636793507,10325111122274)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26505311002098,26624091580177), powerIntervalFromScaled (324274239067/205579776000:ℚ) (27007966834941,27131338027272)⟩,⟨powerIntervalFromScaled (253604491216456227/500000000000000000:ℚ) (3714938133648,3720224073093), powerIntervalFromScaled (303194700184298209/500000000000000000:ℚ) (4820547565249,4825601103768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304), powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377)⟩,⟨powerIntervalFromScaled (260224224598456227/500000000000000000:ℚ) (3857231945574,3862511876629), powerIntervalFromScaled (308254560389548209/500000000000000000:ℚ) (4938345616008,4943351271521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145)⟩,⟨powerIntervalFromScaled (467152297389406227/500000000000000000:ℚ) (9056306083231,9057595189117), powerIntervalFromScaled (522732272827948209/500000000000000000:ℚ) (10669064621750,10670058260205)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (27007966834941,27131338027272), powerIntervalFromScaled (651330995693/411159552000:ℚ) (27261212538857,27386913009650)⟩,⟨powerIntervalFromScaled (539238576370086627/1000000000000000000:ℚ) (4062044656662,4067302774605), powerIntervalFromScaled (595856663210948127/1000000000000000000:ℚ) (4698896044289,4703994693827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402)⟩,⟨powerIntervalFromScaled (549266196611286627/1000000000000000000:ℚ) (4172700531436,4177940645367), powerIntervalFromScaled (604331377186148127/1000000000000000000:ℚ) (4796700921762,4801763653911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31649975038395,31817691197386)⟩,⟨powerIntervalFromScaled (974168685072686627/1000000000000000000:ℚ) (9625437516501,9625965169991), powerIntervalFromScaled (1038934481984548127/1000000000000000000:ℚ) (10572134100005,10572979949998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (651330995693/411159552000:ℚ) (27261212538857,27386913009650), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27515738083445,27643790577987)⟩,⟨powerIntervalFromScaled (136537841965204879/250000000000000000:ℚ) (4138227987991,4143474167809), powerIntervalFromScaled (603232822752863867/1000000000000000000:ℚ) (4783987029168,4789054593428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166)⟩,⟨powerIntervalFromScaled (138637151403104879/250000000000000000:ℚ) (4231367310797,4236596163349), powerIntervalFromScaled (610045910970763867/1000000000000000000:ℚ) (4863007742903,4868044493073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31649975038395,31817691197386), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809)⟩,⟨powerIntervalFromScaled (246256904453654879/250000000000000000:ℚ) (9782347571884,9782656681083), powerIntervalFromScaled (1050333041535063867/1000000000000000000:ℚ) (10741511473189,10742616399077)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27515738083445,27643790577987), powerIntervalFromScaled (656896030811/411159552000:ℚ) (27771544451145,27901971787754)⟩,⟨powerIntervalFromScaled (553016097463263511/1000000000000000000:ℚ) (4214320661288,4219552907111), powerIntervalFromScaled (610561324889171391/1000000000000000000:ℚ) (4869002248161,4874036585187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503)⟩,⟨powerIntervalFromScaled (559766622028463511/1000000000000000000:ℚ) (4289571179470,4294787705471), powerIntervalFromScaled (615696148364071391/1000000000000000000:ℚ) (4928849259529,4933858925918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32239808354455,32413395395315)⟩,⟨powerIntervalFromScaled (995857769860763511/1000000000000000000:ℚ) (9939634091272,9939720509816), powerIntervalFromScaled (1061703685645271391/1000000000000000000:ℚ) (10911312379919,10912680890589)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (656896030811/411159552000:ℚ) (27771544451145,27901971787754), powerIntervalFromScaled (65967854837/41115955200:ℚ) (28028632620977,28161457690795)⟩,⟨powerIntervalFromScaled (279916304354700849/500000000000000000:ℚ) (4290308821293,4295525183767), powerIntervalFromScaled (617842000709969141/1000000000000000000:ℚ) (4953927459771,4958926477378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493)⟩,⟨powerIntervalFromScaled (282460035543650849/500000000000000000:ℚ) (4347299650285,4352502830431), powerIntervalFromScaled (621281900879769141/1000000000000000000:ℚ) (4994212365689,4999193896332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32239808354455,32413395395315), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663)⟩,⟨powerIntervalFromScaled (503329499520200849/500000000000000000:ℚ) (10097143666787,10097284034725), powerIntervalFromScaled (1073046260796769141/1000000000000000000:ℚ) (11081523476931,11083160028734)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (28028632620977,28161457690795), powerIntervalFromScaled (662461065929/411159552000:ℚ) (28287003568565,28422249335349)⟩,⟨powerIntervalFromScaled (113320149290917951/200000000000000000:ℚ) (4366178829781,4371377405860), powerIntervalFromScaled (625074682729988829/1000000000000000000:ℚ) (5038748630465,5043710286029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493), powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477)⟩,⟨powerIntervalFromScaled (114001755884497951/200000000000000000:ℚ) (4404540443232,4409729303611), powerIntervalFromScaled (626802981542788829/1000000000000000000:ℚ) (5059084157419,5064036549714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32835541264734,33015108656501)⟩,⟨powerIntervalFromScaled (203486232891637951/200000000000000000:ℚ) (10254913308061,10255284507855), powerIntervalFromScaled (1084360614845188829/1000000000000000000:ℚ) (11252131563326,11254040560165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (662461065929/411159552000:ℚ) (28287003568565,28422249335349), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (286660178428137231/500000000000000000:ℚ) (4441917259477,4447096192209), powerIntervalFromScaled (632259204865307491/1000000000000000000:ℚ) (5123451929104,5128374229342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (287516287525687231/500000000000000000:ℚ) (4461281481598,4466455093217), powerIntervalFromScaled (632259204865307491/1000000000000000000:ℚ) (5123451929104,5128374229342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32835541264734,33015108656501), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (514087063236587231/500000000000000000:ℚ) (10413016731566,10413622758258), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1318040716237,1330293338385)⟩,⟨powerIntervalFromScaled (196173107322010057/500000000000000000:ℚ) (2554343586423,2559354298755), powerIntervalFromScaled (651939333665597333/1000000000000000000:ℚ) (5357733678938,5362536757759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (301910284693,306774392293), powerIntervalFromScaled (649651937/2141456000:ℚ) (733698726099,742502720452)⟩,⟨powerIntervalFromScaled (225562638218660057/500000000000000000:ℚ) (3131250967022,3136476107936), powerIntervalFromScaled (694627080340697333/1000000000000000000:ℚ) (5877068490695,5881555744147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807), powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315)⟩,⟨powerIntervalFromScaled (188067736675510057/500000000000000000:ℚ) (2401862259462,2406786564629), powerIntervalFromScaled (644172470841397333/1000000000000000000:ℚ) (5264879956737,5269732082558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1318040716237,1330293338385), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (255700894640158537/500000000000000000:ℚ) (3759819031829,3765103907169), powerIntervalFromScaled (748751051908702759/1000000000000000000:ℚ) (6556832236464,6560807323561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (733698726099,742502720452), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (291952116676058537/500000000000000000:ℚ) (4562037833577,4567181822795), powerIntervalFromScaled (807185250922502759/1000000000000000000:ℚ) (7316449543028,7319732921088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (241776414525058537/500000000000000000:ℚ) (3464921796287,3470199142431), powerIntervalFromScaled (732611605180402759/1000000000000000000:ℚ) (6351690029141,6355830840865)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2566105347170,2582092869869)⟩,⟨powerIntervalFromScaled (77578359692649271/125000000000000000:ℚ) (4986533436672,4991518336695), powerIntervalFromScaled (366600515311015701/500000000000000000:ℚ) (6359145844210,6363280797377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479)⟩,⟨powerIntervalFromScaled (87390524885024271/125000000000000000:ℚ) (5932653499163,5937102940526), powerIntervalFromScaled (402727081551815701/500000000000000000:ℚ) (7293572329030,7296878253680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444)⟩,⟨powerIntervalFromScaled (73211720772961771/125000000000000000:ℚ) (4582447342639,4587584940078), powerIntervalFromScaled (352707464455615701/500000000000000000:ℚ) (6010683250018,6015078351805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2566105347170,2582092869869), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2818192772735,2834537755917)⟩,⟨powerIntervalFromScaled (131646478243587449/200000000000000000:ℚ) (5433341208320,5438102642106), powerIntervalFromScaled (44640183606348651/62500000000000000:ℚ) (6120724260051,6125040263776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837)⟩,⟨powerIntervalFromScaled (147898664385187449/200000000000000000:ℚ) (6438910013383,6442981508365), powerIntervalFromScaled (49534430904823651/62500000000000000:ℚ) (7123761058427,7127231100553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819)⟩,⟨powerIntervalFromScaled (123886770205547449/200000000000000000:ℚ) (4972556973271,4977547962348), powerIntervalFromScaled (42459781463792401/62500000000000000:ℚ) (5689555662810,5694164865805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2818192772735,2834537755917), powerIntervalFromScaled (117713675351/205579776000:ℚ) (2949062002913,2965551280027)⟩,⟨powerIntervalFromScaled (168219799985396751/250000000000000000:ℚ) (5610598218155,5615256134587), powerIntervalFromScaled (701943082407756399/1000000000000000000:ℚ) (5967579070887,5972004371147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2007156435676,2021928448837), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2124646269334,2139727092430)⟩,⟨powerIntervalFromScaled (188865404675321751/250000000000000000:ℚ) (6642729006430,6646631949575), powerIntervalFromScaled (783046716113656399/1000000000000000000:ℚ) (6999490388020,7003076861866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897)⟩,⟨powerIntervalFromScaled (158016571963646751/250000000000000000:ℚ) (5121171701181,5126095087347), powerIntervalFromScaled (663179672036156399/1000000000000000000:ℚ) (5493013391035,5497740889902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (117713675351/205579776000:ℚ) (2949062002913,2965551280027), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3083165265877,3099774866528)⟩,⟨powerIntervalFromScaled (336212781984745613/500000000000000000:ℚ) (5605081471872,5609742732565), powerIntervalFromScaled (21911403601675529/31250000000000000:ℚ) (5957931247511,5962363245891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2124646269334,2139727092430), powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508)⟩,⟨powerIntervalFromScaled (378144298685745613/500000000000000000:ℚ) (6653338827713,6657232748767), powerIntervalFromScaled (1530481423069369/1953125000000000:ℚ) (7006790543744,7010370264888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930)⟩,⟨powerIntervalFromScaled (314771770714645613/500000000000000000:ℚ) (5091382908571,5096320347133), powerIntervalFromScaled (10318444383845577/15625000000000000:ℚ) (5459224967882,5463971796753)⟩⟩])))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3083165265877,3099774866528), powerIntervalFromScaled (4901722849/8223191040:ℚ) (3220515063623,3237220270446)⟩,⟨powerIntervalFromScaled (134210356037878207/200000000000000000:ℚ) (5588385061972,5593056396550), powerIntervalFromScaled (174866962795830681/250000000000000000:ℚ) (5936907849367,5941354365802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2370564584509,2386197299760)⟩,⟨powerIntervalFromScaled (151230815451598207/200000000000000000:ℚ) (6651612623304,6655508013895), powerIntervalFromScaled (195801682762955681/250000000000000000:ℚ) (7001576945038,7005161489917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332)⟩,⟨powerIntervalFromScaled (125209137720158207/200000000000000000:ℚ) (5050170519324,5055126986441), powerIntervalFromScaled (164151735227405681/250000000000000000:ℚ) (5413780440521,5418552794122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (4901722849/8223191040:ℚ) (3220515063623,3237220270446), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3361123696198,3377899054596)⟩,⟨powerIntervalFromScaled (668761071040819711/1000000000000000000:ℚ) (5560579575466,5565267527680), powerIntervalFromScaled (696855437105957037/1000000000000000000:ℚ) (5904590721562,5909059346671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2370564584509,2386197299760), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328)⟩,⟨powerIntervalFromScaled (755060817567619711/1000000000000000000:ℚ) (6637588796648,6641496102044), powerIntervalFromScaled (781850485017357037/1000000000000000000:ℚ) (6983898014648,6987498874970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141)⟩,⟨powerIntervalFromScaled (621575735686319711/1000000000000000000:ℚ) (4997658238733,5002638251876), powerIntervalFromScaled (651862485074157037/1000000000000000000:ℚ) (5356812447535,5361616024377)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3361123696198,3377899054596), powerIntervalFromScaled (42457489033/68526592000:ℚ) (3505003268846,3521822596422)⟩,⟨powerIntervalFromScaled (665556829837233409/1000000000000000000:ℚ) (5521758552992,5526469372168), powerIntervalFromScaled (693331412254751489/1000000000000000000:ℚ) (5861084414922,5865582402310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572)⟩,⟨powerIntervalFromScaled (753011761922233409/1000000000000000000:ℚ) (6611329550296,6615259051460), powerIntervalFromScaled (779540999423951489/1000000000000000000:ℚ) (6953825788807,6957454254462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141), powerIntervalFromScaled (33820147243/51394944000:ℚ) (3999251000653,4016022258372)⟩,⟨powerIntervalFromScaled (616136863642233409/1000000000000000000:ℚ) (4933996555216,4939004050852), powerIntervalFromScaled (646150581520951489/1000000000000000000:ℚ) (5288480017775,5293319898753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (42457489033/68526592000:ℚ) (3505003268846,3521822596422), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3652165698772,3669002094471)⟩,⟨powerIntervalFromScaled (661442632408176779/1000000000000000000:ℚ) (5472038548863,5476778082444), powerIntervalFromScaled (688899721921916351/1000000000000000000:ℚ) (5806516263685,5811050423411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833)⟩,⟨powerIntervalFromScaled (750010049271976779/1000000000000000000:ℚ) (6572920881830,6576882578457), powerIntervalFromScaled (776281743430016351/1000000000000000000:ℚ) (6911455935015,6915122978031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (3999251000653,4016022258372), powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902)⟩,⟨powerIntervalFromScaled (609732439565076779/1000000000000000000:ℚ) (4859363059521,4864401271707), powerIntervalFromScaled (639474948741216351/1000000000000000000:ℚ) (5208968884435,5213849412432)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3652165698772,3669002094471), powerIntervalFromScaled (132201862973/205579776000:ℚ) (3802622721546,3819448574517)⟩,⟨powerIntervalFromScaled (328211125193620491/500000000000000000:ℚ) (5411559267524,5416332854691), powerIntervalFromScaled (136712906641589509/200000000000000000:ℚ) (5741036536819,5745613130049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318)⟩,⟨powerIntervalFromScaled (373029513253570491/500000000000000000:ℚ) (6522472652496,6526476147023), powerIntervalFromScaled (154415284284949509/200000000000000000:ℚ) (6856907840900,6860624000443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4343440096954,4360010779937)⟩,⟨powerIntervalFromScaled (301183014922620491/500000000000000000:ℚ) (4773962873208,4779034213116), powerIntervalFromScaled (126367906171389509/200000000000000000:ℚ) (5118491901721,5123416562242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (132201862973/205579776000:ℚ) (3802622721546,3819448574517), powerIntervalFromScaled (263954041/403097600:ℚ) (3956385897173,3973172895368)⟩,⟨powerIntervalFromScaled (40656229152358959/62500000000000000:ℚ) (5340483779219,5345296145624), powerIntervalFromScaled (677330253167527123/1000000000000000000:ℚ) (5664818666371,5669443301238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152)⟩,⟨powerIntervalFromScaled (46322641441208959/62500000000000000:ℚ) (6460118730473,6464173113060), powerIntervalFromScaled (766928990470027123/1000000000000000000:ℚ) (6790324776832,6794100045273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4343440096954,4360010779937), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079)⟩,⟨powerIntervalFromScaled (37127588454165209/62500000000000000:ℚ) (4678029194477,4683135130872), powerIntervalFromScaled (623248515626727123/1000000000000000000:ℚ) (5017289571889,5022260874768)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (3956385897173,3973172895368), powerIntervalFromScaled (137031258847/205579776000:ℚ) (4113466615861,4130185754378)⟩,⟨powerIntervalFromScaled (40229943236882877/62500000000000000:ℚ) (5258998819207,5263853972838), powerIntervalFromScaled (670201549836128227/1000000000000000000:ℚ) (5578059557737,5582737086464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3197050192251,3213740993692)⟩,⟨powerIntervalFromScaled (45957722991170377/62500000000000000:ℚ) (6386017212036,6390130946530), powerIntervalFromScaled (760843680674928227/1000000000000000000:ℚ) (6711874136437,6715717846490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079), powerIntervalFromScaled (12139584997/17131648000:ℚ) (4703122471278,4719350588033)⟩,⟨powerIntervalFromScaled (36547663026539127/62500000000000000:ℚ) (4571823971894,4576964912643), powerIntervalFromScaled (613706355339128227/1000000000000000000:ℚ) (4905630692720,4910650054992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (137031258847/205579776000:ℚ) (4113466615861,4130185754378), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681)⟩,⟨powerIntervalFromScaled (317982493278908089/500000000000000000:ℚ) (5167315176394,5172216304640), powerIntervalFromScaled (662183376751985881/1000000000000000000:ℚ) (5480979988510,5485714405853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3197050192251,3213740993692), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (364273504555508089/500000000000000000:ℚ) (6300350725322,6304531536224), powerIntervalFromScaled (753825019112985881/1000000000000000000:ℚ) (6621747760794,6625668473783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/17131648000:ℚ) (4703122471278,4719350588033), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (287266936964358089/500000000000000000:ℚ) (4455638719487,4460813894167), powerIntervalFromScaled (603217791210285881/1000000000000000000:ℚ) (4783813138320,4788880768334)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681), powerIntervalFromScaled (72137676329/102789888000:ℚ) (4604725498467,4621060220202)⟩,⟨powerIntervalFromScaled (610667971427331759/1000000000000000000:ℚ) (4870242887279,4875276723550), powerIntervalFromScaled (131974994712235327/200000000000000000:ℚ) (5453130665930,5457880949395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276)⟩,⟨powerIntervalFromScaled (704990569419931759/1000000000000000000:ℚ) (6005409448153,6009808268606), powerIntervalFromScaled (150494365972975327/200000000000000000:ℚ) (6604415614407,6608350934750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (6394618467/8565824000:ℚ) (5271929873589,5287363513800)⟩,⟨powerIntervalFromScaled (544037642067531759/1000000000000000000:ℚ) (4114886168175,4120136221406), powerIntervalFromScaled (119676370773955327/200000000000000000:ℚ) (4727972431531,4733060705707)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/102789888000:ℚ) (4604725498467,4621060220202), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4949020794285,4964941865733)⟩,⟨powerIntervalFromScaled (147537319551718289/250000000000000000:ℚ) (4633386432420,4638507508945), powerIntervalFromScaled (638372983366829659/1000000000000000000:ℚ) (5195880228075,5200767280883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697)⟩,⟨powerIntervalFromScaled (171507663877618289/250000000000000000:ℚ) (5771274672217,5775831802360), powerIntervalFromScaled (732745763945729659/1000000000000000000:ℚ) (6353386800875,6357526280430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/8565824000:ℚ) (5271929873589,5287363513800), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5670808375332,5685515932736)⟩,⟨powerIntervalFromScaled (129522967876643289/250000000000000000:ℚ) (3831781300513,3837062867888), powerIntervalFromScaled (571652545854629659/1000000000000000000:ℚ) (4423080744823,4428264737389)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4949020794285,4964941865733), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5678284467312,5692977165985)⟩,⟨powerIntervalFromScaled (52906090299885459/100000000000000000:ℚ) (3950694127682,3955965993192), powerIntervalFromScaled (620918687506874121/1000000000000000000:ℚ) (4989953906232,4994937307508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314)⟩,⟨powerIntervalFromScaled (62750334356595459/100000000000000000:ℚ) (5067332094269,5072280695983), powerIntervalFromScaled (716885465604874121/1000000000000000000:ℚ) (6153785199893,6158076882340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5670808375332,5685515932736), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6516230664244,6528986649039)⟩,⟨powerIntervalFromScaled (44545995469345459/100000000000000000:ℚ) (3074055665641,3079266874130), powerIntervalFromScaled (548739929402174121/1000000000000000000:ℚ) (4166869896949,4172111065677)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5678284467312,5692977165985), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (12010891549014927/31250000000000000:ℚ) (2478747032766,2483716591511), powerIntervalFromScaled (279930776634512769/500000000000000000:ℚ) (4290632394897,4295848685580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (329229376545012769/500000000000000000:ℚ) (5436067020225,5440826924294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6516230664244,6528986649039), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (238033466787912769/500000000000000000:ℚ) (3386954090776,3392223542262)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (796751069/755808000:ℚ) (11218798593429,11224718622995)⟩,⟨powerIntervalFromScaled (10436275401/2000000000000:ℚ) (4682786019,4734620634), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905)⟩,⟨powerIntervalFromScaled (205859753819/2000000000000:ℚ) (362726109147,364457708214), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11218798593429,11224718622995), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (425853389661985881/1000000000000000000:ℚ) (2878696886020,2883848800785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43987269273913229/125000000000000000:ℚ) (2179472468950,2184245545174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (679349143515385881/1000000000000000000:ℚ) (5689465749831,5694075009197)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17394637227781,17438864315077)⟩,⟨powerIntervalFromScaled (154827239438195661/1000000000000000000:ℚ) (657987622036,660563637088), powerIntervalFromScaled (369061555040102759/1000000000000000000:ℚ) (2336255186655,2341138084021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (649651937/513949440:ℚ) (16666236574383,16705333326747)⟩,⟨powerIntervalFromScaled (75321273591995661/1000000000000000000:ℚ) (230007642747,231256882165), powerIntervalFromScaled (295708456207102759/1000000000000000000:ℚ) (1690988642810,1695309576201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405)⟩,⟨powerIntervalFromScaled (406532782375195661/1000000000000000000:ℚ) (2690181704352,2695258348728), powerIntervalFromScaled (645088483472902759/1000000000000000000:ℚ) (5275804416905,5280650893425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17394637227781,17438864315077), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18806497660746,18861065250539)⟩,⟨powerIntervalFromScaled (103501931154758537/500000000000000000:ℚ) (1005094959065,1008416262316), powerIntervalFromScaled (43855790230723311/100000000000000000:ℚ) (3004824527542,3010016824191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16666236574383,16705333326747), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484)⟩,⟨powerIntervalFromScaled (67081898484858537/500000000000000000:ℚ) (533910013141,536161115040), powerIntervalFromScaled (37281504420173311/100000000000000000:ℚ) (2370995785017,2375900933957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405), powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128)⟩,⟨powerIntervalFromScaled (240489689528908537/500000000000000000:ℚ) (3438055678200,3443330591410), powerIntervalFromScaled (73816031326613311/100000000000000000:ℚ) (6421986051199,6426071129508)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18806497660746,18861065250539), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19534837805051,19594933757513)⟩,⟨powerIntervalFromScaled (302764588026759881/1000000000000000000:ℚ) (1750168585136,1754554073221), powerIntervalFromScaled (428931484561297333/1000000000000000000:ℚ) (2909099218843,2914261580629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18923624794381,18979072753434)⟩,⟨powerIntervalFromScaled (237506005410459881/1000000000000000000:ℚ) (1228250062976,1231954028199), powerIntervalFromScaled (367345384153397333/1000000000000000000:ℚ) (2320424899218,2325297411665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741)⟩,⟨powerIntervalFromScaled (600033592587159881/1000000000000000000:ℚ) (4747021915987,4752103253448), powerIntervalFromScaled (740715582784097333/1000000000000000000:ℚ) (6454440218312,6458499192451)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19534837805051,19594933757513), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20278180792254,20344048409941)⟩,⟨powerIntervalFromScaled (327547321696074001/1000000000000000000:ℚ) (1963010852559,1967605390050), powerIntervalFromScaled (458411957558060869/1000000000000000000:ℚ) (3205300512371,3210541466259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18923624794381,18979072753434), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249)⟩,⟨powerIntervalFromScaled (266426020629074001/1000000000000000000:ℚ) (1452378071553,1456407362131), powerIntervalFromScaled (401218809688860869/1000000000000000000:ℚ) (2639040741133,2644093747224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312)⟩,⟨powerIntervalFromScaled (636849051855374001/1000000000000000000:ℚ) (5177796717135,5182692706855), powerIntervalFromScaled (782641588995160869/1000000000000000000:ℚ) (6994208500511,6997799853335)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20278180792254,20344048409941), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20655492857307,20724338601219)⟩,⟨powerIntervalFromScaled (376864309070684909/1000000000000000000:ℚ) (2408654248573,2413582692197), powerIntervalFromScaled (112090201237655251/250000000000000000:ℚ) (3103300314376,3108518835867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249), powerIntervalFromScaled (70812061133/51394944000:ℚ) (20110705569937,20175261670091)⟩,⟨powerIntervalFromScaled (320112967856884909/1000000000000000000:ℚ) (1898358194880,1902892914922), powerIntervalFromScaled (98363277959455251/250000000000000000:ℚ) (2564862443283,2569878624978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732)⟩,⟨powerIntervalFromScaled (698457214058384909/1000000000000000000:ℚ) (5924399084155,5928854188060), powerIntervalFromScaled (194728106350480251/250000000000000000:ℚ) (6945648081509,6949284021805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20655492857307,20724338601219), powerIntervalFromScaled (144578614439/102789888000:ℚ) (21036572958660,21108458915790)⟩,⟨powerIntervalFromScaled (97228373829729767/250000000000000000:ℚ) (2521809020911,2526802421585), powerIntervalFromScaled (115432980550336213/250000000000000000:ℚ) (3239219022069,3244466395188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (20110705569937,20175261670091), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305)⟩,⟨powerIntervalFromScaled (83608691645479767/250000000000000000:ℚ) (2023511363025,2028159102076), powerIntervalFromScaled (102292303963211213/250000000000000000:ℚ) (2715668675872,2720756577652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402)⟩,⟨powerIntervalFromScaled (179187291551154767/250000000000000000:ℚ) (6152078574555,6156371518731), powerIntervalFromScaled (199667956940636213/250000000000000000:ℚ) (7204157716329,7207550772944)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (21036572958660,21108458915790), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21421426788352,21496415461174)⟩,⟨powerIntervalFromScaled (200336070589586927/500000000000000000:ℚ) (2633797211581,2638847714008), powerIntervalFromScaled (474815613447042107/1000000000000000000:ℚ) (3373975775234,3379243663947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20923851833256,20994835163545)⟩,⟨powerIntervalFromScaled (174262322644586927/500000000000000000:ℚ) (2149061569725,2153811502430), powerIntervalFromScaled (424657583684142107/1000000000000000000:ℚ) (2866913035082,2872060776854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730)⟩,⟨powerIntervalFromScaled (367407750395686927/500000000000000000:ℚ) (6379581828541,6383700659463), powerIntervalFromScaled (818210210102642107/1000000000000000000:ℚ) (7462677306888,7465814159864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21421426788352,21496415461174), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21810059999579,21888214303719)⟩,⟨powerIntervalFromScaled (206069113658860057/500000000000000000:ℚ) (2744461056191,2749561262155), powerIntervalFromScaled (487609676984006491/1000000000000000000:ℚ) (3507407467843,3512688051717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20923851833256,20994835163545), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082)⟩,⟨powerIntervalFromScaled (181190365904060057/500000000000000000:ℚ) (2274821124714,2279662849183), powerIntervalFromScaled (439916169920306491/1000000000000000000:ℚ) (3018409425033,3023605611695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262)⟩,⟨powerIntervalFromScaled (376327150222360057/500000000000000000:ℚ) (6606751931471,6610685286592), powerIntervalFromScaled (837525479838306491/1000000000000000000:ℚ) (7721043922165,7723911885504)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21810059999579,21888214303719), powerIntervalFromScaled (296401322689/205579776000:ℚ) (22202478207276,22283861469210)⟩,⟨powerIntervalFromScaled (423309775297775209/1000000000000000000:ℚ) (2853649540216,2858792501771), powerIntervalFromScaled (500111956082501391/1000000000000000000:ℚ) (3639357218619,3644643185552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21754472100799,21832171634711)⟩,⟨powerIntervalFromScaled (376001193429075209/1000000000000000000:ℚ) (2400611568686,2405535108783), powerIntervalFromScaled (454942972632601391/1000000000000000000:ℚ) (3169979724209,3175213445491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414)⟩,⟨powerIntervalFromScaled (770263687964875209/1000000000000000000:ℚ) (6833436463871,6837173566375), powerIntervalFromScaled (856615588602901391/1000000000000000000:ℚ) (7979098954013,7981685970762)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (22202478207276,22283861469210), powerIntervalFromScaled (39681156221/27410636800:ℚ) (22400108429145,22483130045178)⟩,⟨powerIntervalFromScaled (14014148368235037/31250000000000000:ℚ) (3104228650174,3109447397305), powerIntervalFromScaled (49229704734558169/100000000000000000:ℚ) (3556698581740,3561981996475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21754472100799,21832171634711), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21964864091918,22044288311922)⟩,⟨powerIntervalFromScaled (3153532321373603/7812500000000000:ℚ) (2662420445970,2667484433600), powerIntervalFromScaled (44841287401998169/100000000000000000:ℚ) (3103826038825,3109044688147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308)⟩,⟨powerIntervalFromScaled (25059678954441287/31250000000000000:ℚ) (7246801141775,7250152840970), powerIntervalFromScaled (85211961215858169/100000000000000000:ℚ) (7918083630363,7920738170233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (39681156221/27410636800:ℚ) (22400108429145,22483130045178), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22598686988683,22683362943479)⟩,⟨powerIntervalFromScaled (226973934069917077/500000000000000000:ℚ) (3159870430372,3165101977817), powerIntervalFromScaled (124548467647341017/250000000000000000:ℚ) (3619014285499,3624299876795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21964864091918,22044288311922), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647)⟩,⟨powerIntervalFromScaled (205211717208567077/500000000000000000:ℚ) (2727819975654,2732913123406), powerIntervalFromScaled (113902391251541017/250000000000000000:ℚ) (3176757331111,3181992483868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192)⟩,⟨powerIntervalFromScaled (405340435561917077/500000000000000000:ℚ) (7362714573191,7365952041590), powerIntervalFromScaled (215338015965166017/250000000000000000:ℚ) (8043537190525,8046052169666)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22598686988683,22683362943479), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22798214577247,22884560906195)⟩,⟨powerIntervalFromScaled (57421057825916471/125000000000000000:ℚ) (3215061155199,3220304008920), powerIntervalFromScaled (504016371474435531/1000000000000000000:ℚ) (3680877468599,3686163696464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22388938491820,22471867293402)⟩,⟨powerIntervalFromScaled (52141877962603971/125000000000000000:ℚ) (2793133126494,2798253147661), powerIntervalFromScaled (462747010195135531/1000000000000000000:ℚ) (3249612085369,3254861323080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526)⟩,⟨powerIntervalFromScaled (102424229229403971/125000000000000000:ℚ) (7478430118954,7481550940407), powerIntervalFromScaled (870526902707535531/1000000000000000000:ℚ) (8168820474093,8171193281044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22798214577247,22884560906195), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22998691883908,23086724672983)⟩,⟨powerIntervalFromScaled (116178574178151909/250000000000000000:ℚ) (3269784090994,3275036811603), powerIntervalFromScaled (509764297441826737/1000000000000000000:ℚ) (3742270724847,3747556108346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22388938491820,22471867293402), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399)⟩,⟨powerIntervalFromScaled (105946672042476909/250000000000000000:ℚ) (2858340526834,2863485189139), powerIntervalFromScaled (469824975883426737/1000000000000000000:ℚ) (3322370582228,3327631544916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890)⟩,⟨powerIntervalFromScaled (207012098143401909/250000000000000000:ℚ) (7593930155965,7596931986382), powerIntervalFromScaled (879643889432526737/1000000000000000000:ℚ) (8293915226644,8296143325576)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22998691883908,23086724672983), powerIntervalFromScaled (604876135063/411159552000:ℚ) (23200119595466,23289854981092)⟩,⟨powerIntervalFromScaled (234992569104318249/500000000000000000:ℚ) (3324022836628,3329284038812), powerIntervalFromScaled (515437398326390491/1000000000000000000:ℚ) (3803176970601,3808460087285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22817405885855,22903913304576)⟩,⟨powerIntervalFromScaled (215189106575268249/500000000000000000:ℚ) (2923423206285,2928590331700), powerIntervalFromScaled (476843230674790491/1000000000000000000:ℚ) (3395013481864,3400283867852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009)⟩,⟨powerIntervalFromScaled (418322163710018249/500000000000000000:ℚ) (7709197292058,7712077859027), powerIntervalFromScaled (888702787118090491/1000000000000000000:ℚ) (8418803421326,8420884351681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (23200119595466,23289854981092), powerIntervalFromScaled (607290833/411159552:ℚ) (23402498396468,23493952565383)⟩,⟨powerIntervalFromScaled (29698797314560683/62500000000000000:ℚ) (3377761315371,3383029667310), powerIntervalFromScaled (13025885657771873/25000000000000000:ℚ) (3863579437184,3868858922505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22817405885855,22903913304576), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616)⟩,⟨powerIntervalFromScaled (27306836629491933/62500000000000000:ℚ) (2988362580913,2993550045454), powerIntervalFromScaled (12095038635854373/25000000000000000:ℚ) (3467521810705,3472799376386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774)⟩,⟨powerIntervalFromScaled (52823838787398183/62500000000000000:ℚ) (7824214360896,7826971463297), powerIntervalFromScaled (22442584028749373/25000000000000000:ℚ) (8543467253932,8545398630054)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23402498396468,23493952565383), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23605828969223,23699018158343)⟩,⟨powerIntervalFromScaled (60037615658307947/125000000000000000:ℚ) (3430983767224,3436257989990), powerIntervalFromScaled (263279067941389859/500000000000000000:ℚ) (3923461663731,3928736210450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23250273155513,23340433731978)⟩,⟨powerIntervalFromScaled (55422499553070447/125000000000000000:ℚ) (3053140439361,3058346172862), powerIntervalFromScaled (245349846623139859/500000000000000000:ℚ) (3539876948979,3545159508572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263)⟩,⟨powerIntervalFromScaled (106707432054207947/125000000000000000:ℚ) (7938964417074,7941595924688), powerIntervalFromScaled (453322689587389859/500000000000000000:ℚ) (8667889138213,8669668648979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23605828969223,23699018158343), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23810111993820,23905052490105)⟩,⟨powerIntervalFromScaled (242672708547197933/500000000000000000:ℚ) (3483674741676,3488953608623), powerIntervalFromScaled (532005283790910239/1000000000000000000:ℚ) (3982807490403,3988075847985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23250273155513,23340433731978), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918)⟩,⟨powerIntervalFromScaled (224894917861697933/500000000000000000:ℚ) (3117738929868,3122960915730), powerIntervalFromScaled (497537449372210239/1000000000000000000:ℚ) (3612060618998,3617346044283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757)⟩,⟨powerIntervalFromScaled (431039110657047933/500000000000000000:ℚ) (8053430731460,8055934584572), powerIntervalFromScaled (915528611056110239/1000000000000000000:ℚ) (8792051701360,8793677109797)⟩⟩])

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089)⟩ ![
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23810111993820,23905052490105), powerIntervalFromScaled (81777010379/54821273600:ℚ) (23912610887483,24008433160564)⟩,⟨powerIntervalFromScaled (498065275474693559/1000000000000000000:ℚ) (3617651707725,3622937268004), powerIntervalFromScaled (131753579053503127/250000000000000000:ℚ) (3928420919897,3933694998502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918), powerIntervalFromScaled (304686758453/205579776000:ℚ) (23577815138303,23670764802503)⟩,⟨powerIntervalFromScaled (463889964175993559/1000000000000000000:ℚ) (3261326837898,3266578120099), powerIntervalFromScaled (123311870101978127/250000000000000000:ℚ) (3566719423146,3572003292965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27730860893592,27860909802148)⟩,⟨powerIntervalFromScaled (878188770359193559/1000000000000000000:ℚ) (8273909376707,8276160801001), powerIntervalFromScaled (228065495093103127/250000000000000000:ℚ) (8746328861781,8748011312777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (81777010379/54821273600:ℚ) (23912610887483,24008433160564), powerIntervalFromScaled (614534926811/411159552000:ℚ) (24015348148142,24112056288463)⟩,⟨powerIntervalFromScaled (3128524363334563/6250000000000000:ℚ) (3644155666893,3649441698597), powerIntervalFromScaled (529647233279251877/1000000000000000000:ℚ) (3957082512118,3962353709553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304686758453/205579776000:ℚ) (23577815138303,23670764802503), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23687547133599,23781435910517)⟩,⟨powerIntervalFromScaled (2919277020097063/6250000000000000:ℚ) (3294137743810,3299394431282), powerIntervalFromScaled (496585195484651877/1000000000000000000:ℚ) (3601980587644,3607265738139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27730860893592,27860909802148), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766)⟩,⟨powerIntervalFromScaled (344683163572043/390625000000000:ℚ) (8331696596731,8333880456701), powerIntervalFromScaled (916623433109551877/1000000000000000000:ℚ) (8807392626459,8808998819490)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148)⟩ ![
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (24015348148142,24112056288463), powerIntervalFromScaled (1231484551559/822319104000:ℚ) (24118323860190,24215921964416)⟩,⟨powerIntervalFromScaled (125760874686308797/250000000000000000:ℚ) (3670517916121,3675804142145), powerIntervalFromScaled (266130550611417961/500000000000000000:ℚ) (3985601462223,3990869496980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23687547133599,23781435910517), powerIntervalFromScaled (101995354109/68526592000:ℚ) (23797554972458,23892387583476)⟩,⟨powerIntervalFromScaled (117565849322733797/250000000000000000:ℚ) (3326894006001,3332155621558), powerIntervalFromScaled (249953831564417961/500000000000000000:ℚ) (3637188811784,3642474746468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766), powerIntervalFromScaled (65905303627/41115955200:ℚ) (27970727264271,28103011323495)⟩,⟨powerIntervalFromScaled (221643528506933797/250000000000000000:ℚ) (8389404278685,8391520093663), powerIntervalFromScaled (460485018565367961/500000000000000000:ℚ) (8868381243883,8869910666746)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (1231484551559/822319104000:ℚ) (24118323860190,24215921964416), powerIntervalFromScaled (51412468729/34263296000:ℚ) (24221538107884,24320030278888)⟩,⟨powerIntervalFromScaled (12637601244206059/25000000000000000:ℚ) (3696736626540,3702022776162), powerIntervalFromScaled (267427945268166463/500000000000000000:ℚ) (4013975867487,4019240464824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101995354109/68526592000:ℚ) (23797554972458,23892387583476), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703)⟩,⟨powerIntervalFromScaled (11835679024876059/25000000000000000:ℚ) (3359593517087,3364859590214), powerIntervalFromScaled (251607428058916463/500000000000000000:ℚ) (3672341934273,3677628163663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (27970727264271,28103011323495), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046)⟩,⟨powerIntervalFromScaled (22268609754408559/25000000000000000:ℚ) (8447030402624,8449077700666), powerIntervalFromScaled (462650882276066463/500000000000000000:ℚ) (8929292626226,8930744775782)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765)⟩ ![
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (24221538107884,24320030278888), powerIntervalFromScaled (72724349849/48371712000:ℚ) (24324990975347,24424381322206)⟩,⟨powerIntervalFromScaled (101589104756947543/200000000000000000:ℚ) (3722809987005,3728095795848), powerIntervalFromScaled (268715785921717129/500000000000000000:ℚ) (4042203842731,4047464734633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703), powerIntervalFromScaled (307285366201/205579776000:ℚ) (24018398602879,24115133077327)⟩,⟨powerIntervalFromScaled (95315117807847543/200000000000000000:ℚ) (3392234189300,3397504256130), powerIntervalFromScaled (253253373677767129/500000000000000000:ℚ) (3707437813017,3712723854617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046), powerIntervalFromScaled (110275274003/68526592000:ℚ) (28211712255784,28346251479963)⟩,⟨powerIntervalFromScaled (178979940255727543/200000000000000000:ℚ) (8504572961087,8506551278946), powerIntervalFromScaled (464809293809567129/500000000000000000:ℚ) (8990124698095,8991499080240)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (72724349849/48371712000:ℚ) (24324990975347,24424381322206), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24428682546566,24528975184548)⟩,⟨powerIntervalFromScaled (51036789349905571/100000000000000000:ℚ) (3748736203914,3754021413905), powerIntervalFromScaled (539988115897050069/1000000000000000000:ℚ) (4070283520130,4075540445269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (307285366201/205579776000:ℚ) (24018398602879,24115133077327), powerIntervalFromScaled (51322503023/34263296000:ℚ) (24129234604992,24226927124279)⟩,⟨powerIntervalFromScaled (47970865625225571/100000000000000000:ℚ) (3424813954182,3430087557481), powerIntervalFromScaled (509783309870150069/1000000000000000000:ℚ) (3742474324821,3747759703101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110275274003/68526592000:ℚ) (28211712255784,28346251479963), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618)⟩,⟨powerIntervalFromScaled (89904002154275571/100000000000000000:ℚ) (8562029958977,8563938842077), powerIntervalFromScaled (933920478704050069/1000000000000000000:ℚ) (9050875396396,9052171526039)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946)⟩ ![
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24428682546566,24528975184548), powerIntervalFromScaled (413714447769/274106368000:ℚ) (24532612905394,24633811955954)⟩,⟨powerIntervalFromScaled (256385565868401263/500000000000000000:ℚ) (3774513501045,3779797860372), powerIntervalFromScaled (67815686697494777/125000000000000000:ℚ) (4098213049075,4103465752768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (24129234604992,24226927124279), powerIntervalFromScaled (12343386803/8223191040:ℚ) (24240346871769,24339002188301)⟩,⟨powerIntervalFromScaled (241413168789701263/500000000000000000:ℚ) (3457330762303,3462607451442), powerIntervalFromScaled (64130564601832277/125000000000000000:ℚ) (3777449365133,3782733611509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618), powerIntervalFromScaled (332125125883/205579776000:ℚ) (28453816660772,28590631123214)⟩,⟨powerIntervalFromScaled (451582662647801263/500000000000000000:ℚ) (8619399413442,8621238415851), powerIntervalFromScaled (117275926288244777/125000000000000000:ℚ) (9111542670233,9112760071268)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (413714447769/274106368000:ℚ) (24532612905394,24633811955954), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24636782135551,24738891726320)⟩,⟨powerIntervalFromScaled (515155211443590071/1000000000000000000:ℚ) (3800140119385,3805423382457), powerIntervalFromScaled (545043675902061651/1000000000000000000:ℚ) (4125990595994,4131238830162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8223191040:ℚ) (24240346871769,24339002188301), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941)⟩,⟨powerIntervalFromScaled (485928608081090071/1000000000000000000:ℚ) (3489782582969,3495061913908), powerIntervalFromScaled (516290341464161651/1000000000000000000:ℚ) (3812360847758,3817643500568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332125125883/205579776000:ℚ) (28453816660772,28590631123214), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788)⟩,⟨powerIntervalFromScaled (907275586981390071/1000000000000000000:ℚ) (8676679353755,8678448038160), powerIntervalFromScaled (942479355048861651/1000000000000000000:ℚ) (9172124480788,9173262686071)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587)⟩ ![
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24636782135551,24738891726320), powerIntervalFromScaled (1245972739181/822319104000:ℚ) (24741190320621,24844214585400)⟩,⟨powerIntervalFromScaled (517520105684346597/1000000000000000000:ℚ) (3825614316977,3830896244382), powerIntervalFromScaled (547542634000362883/1000000000000000000:ℚ) (4153614344208,4158857867336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941), powerIntervalFromScaled (103294657983/68526592000:ℚ) (24463400618415,24563995817555)⟩,⟨powerIntervalFromScaled (489015442932246597/1000000000000000000:ℚ) (3522167403954,3527448939219), powerIntervalFromScaled (519520757215862883/1000000000000000000:ℚ) (3847206704603,3852487309090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788), powerIntervalFromScaled (333424429757/205579776000:ℚ) (28697041269326,28836151102206)⟩,⟨powerIntervalFromScaled (911370781161446597/1000000000000000000:ℚ) (8733867821212,8735565758895), powerIntervalFromScaled (946736285680962883/1000000000000000000:ℚ) (9232618801210,9233677352533)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (1245972739181/822319104000:ℚ) (24741190320621,24844214585400), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24845837544058,24949780622808)⟩,⟨powerIntervalFromScaled (259932893820718967/500000000000000000:ℚ) (3850934368756,3856214727218), powerIntervalFromScaled (275011169568679837/500000000000000000:ℚ) (4181082493775,4186321070868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103294657983/68526592000:ℚ) (24463400618415,24563995817555), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24575342307382,24676914607308)⟩,⟨powerIntervalFromScaled (246043408710418967/500000000000000000:ℚ) (3554483231228,3559766539889), powerIntervalFromScaled (261367868793679837/500000000000000000:ℚ) (3881984885423,3887262993710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (28697041269326,28836151102206), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167)⟩,⟨powerIntervalFromScaled (457725441255968967/500000000000000000:ℚ) (8790962869011,8792589639816), powerIntervalFromScaled (475489087536629837/500000000000000000:ℚ) (9293023616511,9294002064574)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793)⟩ ![
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24845837544058,24949780622808), powerIntervalFromScaled (250160427011/164463820800:ℚ) (24950723889181,25055589928018)⟩,⟨powerIntervalFromScaled (522192230614929183/1000000000000000000:ℚ) (3876098566409,3881377128746), powerIntervalFromScaled (276241381350015059/500000000000000000:ℚ) (4208393261344,4213626663889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24575342307382,24676914607308), powerIntervalFromScaled (311183277823/205579776000:ℚ) (24687560679212,24790114863175)⟩,⟨powerIntervalFromScaled (495142706947329183/1000000000000000000:ℚ) (3586728088705,3592012746352), powerIntervalFromScaled (262967628107865059/500000000000000000:ℚ) (3916693357571,3921968528638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167), powerIntervalFromScaled (111574577877/68526592000:ℚ) (28941386869005,29082812263207)⟩,⟨powerIntervalFromScaled (919515865824229183/1000000000000000000:ℚ) (8847962562154,8849517754467), powerIntervalFromScaled (477602498109465059/500000000000000000:ℚ) (9353336923458,9354234827849)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (250160427011/164463820800:ℚ) (24950723889181,25055589928018), powerIntervalFromScaled (39163026031/25697472000:ℚ) (25055849439179,25161642590361)⟩,⟨powerIntervalFromScaled (524499408020393181/1000000000000000000:ℚ) (3901105218214,3906381763299), powerIntervalFromScaled (554923876198630489/1000000000000000000:ℚ) (4235544880013,4240772885930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311183277823/205579776000:ℚ) (24687560679212,24790114863175), powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941)⟩,⟨powerIntervalFromScaled (498183087023493181/1000000000000000000:ℚ) (3618900017984,3624185606707), powerIntervalFromScaled (529119286856630489/1000000000000000000:ℚ) (3951330105758,3956601905424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111574577877/68526592000:ℚ) (28941386869005,29082812263207), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691)⟩,⟨powerIntervalFromScaled (923565706002793181/1000000000000000000:ℚ) (8904864977333,8906348188051), powerIntervalFromScaled (959416722231630489/1000000000000000000:ℚ) (9413556730467,9414373659631)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180)⟩ ![
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (25055849439179,25161642590361), powerIntervalFromScaled (418543843643/274106368000:ℚ) (25161214277108,25267938699033)⟩,⟨powerIntervalFromScaled (26339364669419779/50000000000000000:ℚ) (3925952648905,3931226961619), powerIntervalFromScaled (139336412816507311/250000000000000000:ℚ) (4262535599188,4267757992796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941), powerIntervalFromScaled (312482581697/205579776000:ℚ) (24912827887686,25017360220202)⟩,⟨powerIntervalFromScaled (25060396663554779/50000000000000000:ℚ) (3650997078107,3656283186472), powerIntervalFromScaled (133071950845732311/250000000000000000:ℚ) (3985893131819,3991161132714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691), powerIntervalFromScaled (67204607501/41115955200:ℚ) (29186854244858,29330615449822)⟩,⟨powerIntervalFromScaled (46380018903234779/50000000000000000:ℚ) (8961668202829,8963079037338), powerIntervalFromScaled (240903331586232311/250000000000000000:ℚ) (9473681057506,9474416588721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (418543843643/274106368000:ℚ) (25161214277108,25267938699033), powerIntervalFromScaled (629023114433/411159552000:ℚ) (25266818485894,25374478343086)⟩,⟨powerIntervalFromScaled (529055860363518233/1000000000000000000:ℚ) (3950639199531,3955911070721), powerIntervalFromScaled (13993701491400441/25000000000000000:ℚ) (4289363684446,4294580256414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312482581697/205579776000:ℚ) (24912827887686,25017360220202), powerIntervalFromScaled (156566116817/102789888000:ℚ) (25025876931997,25131405544367)⟩,⟨powerIntervalFromScaled (504217221421318233/1000000000000000000:ℚ) (3683017345319,3688303568344), powerIntervalFromScaled (13386019494602941/25000000000000000:ℚ) (4020380454489,4025644236033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (29186854244858,29330615449822), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636)⟩,⟨powerIntervalFromScaled (931619857138518233/1000000000000000000:ℚ) (9018370338411,9019708410553), powerIntervalFromScaled (24194869547775441/25000000000000000:ℚ) (9533707935989,9534361655341)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184)⟩ ![
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (25266818485894,25374478343086), powerIntervalFromScaled (1260460926803/822319104000:ℚ) (25372662148330,25481261611437)⟩,⟨powerIntervalFromScaled (33206567668970719/62500000000000000:ℚ) (3975163227319,3980432453755), powerIntervalFromScaled (22485242929718771/40000000000000000:ℚ) (4316027417408,4321237964714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (25025876931997,25131405544367), powerIntervalFromScaled (104593961857/68526592000:ℚ) (25139203074510,25245732780656)⟩,⟨powerIntervalFromScaled (31700682957114469/62500000000000000:ℚ) (3714958912841,3720244851972), powerIntervalFromScaled (21543127606594771/40000000000000000:ℚ) (4054790109177,4060049257556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636), powerIntervalFromScaled (337322341379/205579776000:ℚ) (29433444179438,29579561503005)⟩,⟨powerIntervalFromScaled (58476507403976969/62500000000000000:ℚ) (9074969495239,9076234427290), powerIntervalFromScaled (38878442495990771/40000000000000000:ℚ) (9593635408684,9594206911038)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1260460926803/822319104000:ℚ) (25372662148330,25481261611437), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25478745347082,25588288592863)⟩,⟨powerIntervalFromScaled (533534934277628271/1000000000000000000:ℚ) (3999523105535,4004789489866), powerIntervalFromScaled (282247332010106199/500000000000000000:ℚ) (4342525095601,4347729421490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104593961857/68526592000:ℚ) (25139203074510,25245732780656), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103)⟩,⟨powerIntervalFromScaled (510189026895628271/1000000000000000000:ℚ) (3746819890640,3752105153728), powerIntervalFromScaled (270850004372106199/500000000000000000:ℚ) (4089120147750,4094374255894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (29433444179438,29579561503005), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640)⟩,⟨powerIntervalFromScaled (939613137388428271/1000000000000000000:ℚ) (9131463795756,9132655218396), powerIntervalFromScaled (488056070698956199/500000000000000000:ℚ) (9653461529615,9653950418593)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25478745347082,25588288592863), powerIntervalFromScaled (1265290322677/822319104000:ℚ) (25585068164684,25695559376004)⟩,⟨powerIntervalFromScaled (133936347266699597/250000000000000000:ℚ) (4023717223367,4028980574079), powerIntervalFromScaled (283419402049770263/500000000000000000:ℚ) (4368855032342,4374052946281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103), powerIntervalFromScaled (63016237889/41115955200:ℚ) (25366687067534,25475233433557)⟩,⟨powerIntervalFromScaled (128287874055049597/250000000000000000:ℚ) (3778598405211,3783882606487), powerIntervalFromScaled (272403104927420263/500000000000000000:ℚ) (4123368638330,4128617305886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640), powerIntervalFromScaled (6639640103/4030976000:ℚ) (29681157452820,29829651261083)⟩,⟨powerIntervalFromScaled (235896722342649597/250000000000000000:ℚ) (9187851373605,9188968925891), powerIntervalFromScaled (490123996303720263/500000000000000000:ℚ) (9713184363964,9713590251913)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1265290322677/822319104000:ℚ) (25585068164684,25695559376004), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25691630683542,25803074049363)⟩,⟨powerIntervalFromScaled (10758728423232743/20000000000000000:ℚ) (4047743985789,4053004117160), powerIntervalFromScaled (284581732854816839/500000000000000000:ℚ) (4395015556608,4400206874242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63016237889/41115955200:ℚ) (25366687067534,25475233433557), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25480845124305,25590407071680)⟩,⟨powerIntervalFromScaled (10321966228932743/20000000000000000:ℚ) (3810292599365,3815575359416), powerIntervalFromScaled (273948383970666839/500000000000000000:ℚ) (4157533665080,4162776498388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6639640103/4030976000:ℚ) (29681157452820,29829651261083), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720)⟩,⟨powerIntervalFromScaled (18950906999504743/20000000000000000:ℚ) (9244130373527,9245173702868), powerIntervalFromScaled (492184294922666839/500000000000000000:ℚ) (9772801987985,9773124495957)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609)⟩ ![
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25691630683542,25803074049363), powerIntervalFromScaled (423373239517/274106368000:ℚ) (25798432985933,25910832701306)⟩,⟨powerIntervalFromScaled (540108004762068679/1000000000000000000:ℚ) (4071601813441,4076858545497), powerIntervalFromScaled (142867155298930017/250000000000000000:ℚ) (4421005012921,4426189556032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25480845124305,25590407071680), powerIntervalFromScaled (316380493319/205579776000:ℚ) (25595280691798,25705863064949)⟩,⟨powerIntervalFromScaled (519029448838368679/1000000000000000000:ℚ) (3841900632018,3847181577760), powerIntervalFromScaled (137742914390005017/250000000000000000:ℚ) (4191613328011,4196849940082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720), powerIntervalFromScaled (339920949127/205579776000:ℚ) (29929994842620,30080885559770)⟩,⟨powerIntervalFromScaled (951488494874068679/1000000000000000000:ℚ) (9300298951267,9301267713393), powerIntervalFromScaled (247118476760530017/250000000000000000:ℚ) (9832312488909,9832551246629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (423373239517/274106368000:ℚ) (25798432985933,25910832701306), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25905475154003,26018835420062)⟩,⟨powerIntervalFromScaled (542260114176456541/1000000000000000000:ℚ) (4095289142514,4100542300984), powerIntervalFromScaled (71719280377207379/125000000000000000:ℚ) (4446821761226,4451999357685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (316380493319/205579776000:ℚ) (25595280691798,25705863064949), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659)⟩,⟨powerIntervalFromScaled (521944884762956541/1000000000000000000:ℚ) (3873420677995,3878699442650), powerIntervalFromScaled (69253856672169879/125000000000000000:ℚ) (4225605742787,4230835753275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (29929994842620,30080885559770), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292)⟩,⟨powerIntervalFromScaled (955416299845156541/1000000000000000000:ℚ) (9356355273493,9357249132432), powerIntervalFromScaled (124070489780082379/125000000000000000:ℚ) (9891713964851,9891868610694)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25905475154003,26018835420062), powerIntervalFromScaled (50997964577/32892764160:ℚ) (26012757269774,26127082293727)⟩,⟨powerIntervalFromScaled (544392723820163287/1000000000000000000:ℚ) (4118804424626,4124053840896), powerIntervalFromScaled (576020303750453797/1000000000000000000:ℚ) (4472464176791,4477634660515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659), powerIntervalFromScaled (105893265731/68526592000:ℚ) (25824984769561,25937622557920)⟩,⟨powerIntervalFromScaled (524844595690863287/1000000000000000000:ℚ) (3904850927828,3910127150897), powerIntervalFromScaled (557074330169753797/1000000000000000000:ℚ) (4259509040538,4264732075716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292), powerIntervalFromScaled (341220253001/205579776000:ℚ) (30179957124010,30333265232185)⟩,⟨powerIntervalFromScaled (959328740771163287/1000000000000000000:ℚ) (9412297517698,9413116145744), powerIntervalFromScaled (996638597596253797/1000000000000000000:ℚ) (9951004524739,9951074705701)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (50997964577/32892764160:ℚ) (26012757269774,26127082293727), powerIntervalFromScaled (12523174631/8061952000:ℚ) (26120279415139,26235573410258)⟩,⟨powerIntervalFromScaled (546505808215122763/1000000000000000000:ℚ) (4142146126711,4147391637785), powerIntervalFromScaled (72283347010216801/125000000000000000:ℚ) (4497930650079,4503093860989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105893265731/68526592000:ℚ) (25824984769561,25937622557920), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25940253484702,26053926277661)⟩,⟨powerIntervalFromScaled (527728558193822763/1000000000000000000:ℚ) (3936189587559,3941462914798), powerIntervalFromScaled (70012757852754301/125000000000000000:ℚ) (4293321367674,4298537060408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (30179957124010,30333265232185), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186)⟩,⟨powerIntervalFromScaled (963225793638722763/1000000000000000000:ℚ) (9468123872112,9468866949799), powerIntervalFromScaled (125087239921816801/125000000000000000:ℚ) (10010167659879,10010182288214)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (26120279415139,26235573410258), powerIntervalFromScaled (1279778510299/822319104000:ℚ) (26228041671862,26344308857479)⟩,⟨powerIntervalFromScaled (548599341989227341/1000000000000000000:ℚ) (4165312730917,4170554179365), powerIntervalFromScaled (72561704101431947/125000000000000000:ℚ) (4523219586649,4528375370623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25940253484702,26053926277661), powerIntervalFromScaled (318979101067/205579776000:ℚ) (26055800120313,26170512792628)⟩,⟨powerIntervalFromScaled (530596748945527341/1000000000000000000:ℚ) (3967434878571,3972704961963), powerIntervalFromScaled (70389253290794447/125000000000000000:ℚ) (4327040885704,4332248875426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186), powerIntervalFromScaled (913385485/548212736:ℚ) (30431045069738,30586791108873)⟩,⟨powerIntervalFromScaled (967107434538227341/1000000000000000000:ℚ) (9523832535630,9524499751705), powerIntervalFromScaled (125592732243856947/125000000000000000:ℚ) (10069145612069,10069245385536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1279778510299/822319104000:ℚ) (26228041671862,26344308857479), powerIntervalFromScaled (320548302059/205579776000:ℚ) (26336044121583,26453288723080)⟩,⟨powerIntervalFromScaled (550673299874298077/1000000000000000000:ℚ) (4188302734482,4193539968398), powerIntervalFromScaled (29135042342578557/50000000000000000:ℚ) (4548329407058,4553477615885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318979101067/205579776000:ℚ) (26055800120313,26170512792628), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384)⟩,⟨powerIntervalFromScaled (533449144719398077/1000000000000000000:ℚ) (3998585037387,4003851535116), powerIntervalFromScaled (28305509789098557/50000000000000000:ℚ) (4360665771064,4365865703750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (30431045069738,30586791108873), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666)⟩,⟨powerIntervalFromScaled (970973639661898077/1000000000000000000:ℚ) (9579421717709,9580012769103), powerIntervalFromScaled (50438519390508557/50000000000000000:ℚ) (10128006711636,10128191957536)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (26336044121583,26453288723080), powerIntervalFromScaled (428202635391/274106368000:ℚ) (26444286845814,26562513094617)⟩,⟨powerIntervalFromScaled (276363828353461509/500000000000000000:ℚ) (4211114649650,4216347522607), powerIntervalFromScaled (292444195612058497/500000000000000000:ℚ) (4573258546745,4578399038083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384), powerIntervalFromScaled (18839906173/12092928000:ℚ) (26287727560803,26404534646315)⟩,⟨powerIntervalFromScaled (268142861194361509/500000000000000000:ℚ) (4029638315507,4034900891933), powerIntervalFromScaled (284545273196958497/500000000000000000:ℚ) (4394194214950,4399385743089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666), powerIntervalFromScaled (343818860749/205579776000:ℚ) (30683259450141,30841464017823)⟩,⟨powerIntervalFromScaled (487412192651961509/500000000000000000:ℚ) (9634889638305,9635404230106), powerIntervalFromScaled (506391741772358497/500000000000000000:ℚ) (10186749118380,10187020155501)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (428202635391/274106368000:ℚ) (26444286845814,26562513094617), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26552769925943,26671982059512)⟩,⟨powerIntervalFromScaled (554762387425689053/1000000000000000000:ℚ) (4233747003545,4238975374550), powerIntervalFromScaled (587056239060760011/1000000000000000000:ℚ) (4598005455941,4603138093268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12092928000:ℚ) (26287727560803,26404534646315), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26404108569189,26521970203626)⟩,⟨powerIntervalFromScaled (539106458924589053/1000000000000000000:ℚ) (4060592979221,4065851304851), powerIntervalFromScaled (572055053472160011/1000000000000000000:ℚ) (4427624423145,4432807205716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (30683259450141,30841464017823), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447)⟩,⟨powerIntervalFromScaled (978659647858389053/1000000000000000000:ℚ) (9690234527770,9690672373193), powerIntervalFromScaled (1016781119854260011/1000000000000000000:ℚ) (10245371002469,10245728141113)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26552769925943,26671982059512), powerIntervalFromScaled (1289437302047/822319104000:ℚ) (26661493443230,26781695705053)⟩,⟨powerIntervalFromScaled (556777467072258527/1000000000000000000:ℚ) (4256198338097,4261422071541), powerIntervalFromScaled (29460218180100433/50000000000000000:ℚ) (4622568599570,4627693252140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26404108569189,26521970203626), powerIntervalFromScaled (21438513921/13705318400:ℚ) (26520767905057,26639688993340)⟩,⟨powerIntervalFromScaled (541911331396858527/1000000000000000000:ℚ) (4091447309460,4096701060921), powerIntervalFromScaled (28750184621535433/50000000000000000:ℚ) (4460954615862,4466128318304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447), powerIntervalFromScaled (345118164623/205579776000:ℚ) (30936601033165,31097284784481)⟩,⟨powerIntervalFromScaled (982479403820158527/1000000000000000000:ℚ) (9745454626800,9745815447162), powerIntervalFromScaled (51038163577240433/50000000000000000:ℚ) (10303870544356,10304314086365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (1289437302047/822319104000:ℚ) (26661493443230,26781695705053), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26770457478813,26891654118398)⟩,⟨powerIntervalFromScaled (55877287078882663/100000000000000000:ℚ) (4278467209922,4283686175540), powerIntervalFromScaled (591332738196147009/1000000000000000000:ℚ) (4646946457152,4652062999951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/13705318400:ℚ) (26520767905057,26639688993340), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304)⟩,⟨powerIntervalFromScaled (54470031697152663/100000000000000000:ℚ) (4122199601611,4127448461627), powerIntervalFromScaled (577936438786747009/1000000000000000000:ℚ) (4494183027584,4499347321771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (30936601033165,31097284784481), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712)⟩,⟨powerIntervalFromScaled (98628362978232663/100000000000000000:ℚ) (9800548186333,9800831711020), powerIntervalFromScaled (1024729913527547009/1000000000000000000:ℚ) (10362245934698,10362776173484)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388)⟩ ![
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26770457478813,26891654118398), powerIntervalFromScaled (1294266697921/822319104000:ℚ) (26879662113704,27001857386572)⟩,⟨powerIntervalFromScaled (140187143454652157/250000000000000000:ℚ) (4300552190246,4305766263065), powerIntervalFromScaled (296720668149298209/500000000000000000:ℚ) (4671137522717,4676245836414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304), powerIntervalFromScaled (322877012689/205579776000:ℚ) (26754921964395,26875976705187)⟩,⟨powerIntervalFromScaled (136868348227777157/250000000000000000:ℚ) (4152848165373,4158091822732), powerIntervalFromScaled (290426634080048209/500000000000000000:ℚ) (4527307906913,4532462471128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712), powerIntervalFromScaled (115472489499/68526592000:ℚ) (31191070584378,31354254231771)⟩,⟨powerIntervalFromScaled (247518075609127157/250000000000000000:ℚ) (9855513467483,9855719433928), powerIntervalFromScaled (514340510409248209/500000000000000000:ℚ) (10420495374291,10421112594862)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (1294266697921/822319104000:ℚ) (26879662113704,27001857386572), powerIntervalFromScaled (648340697929/411159552000:ℚ) (26989107428791,27112305596466)⟩,⟨powerIntervalFromScaled (140676137876049851/250000000000000000:ℚ) (4322451864802,4327660925098), powerIntervalFromScaled (297765065735174771/500000000000000000:ℚ) (4695140304703,4700240275606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322877012689/205579776000:ℚ) (26754921964395,26875976705187), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26872416890025,26994545844480)⟩,⟨powerIntervalFromScaled (137557634143324851/250000000000000000:ℚ) (4183391324594,4188629474122), powerIntervalFromScaled (291877078135874771/500000000000000000:ℚ) (4560327516416,4565472035320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (31191070584378,31354254231771), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131)⟩,⟨powerIntervalFromScaled (248461349642899851/250000000000000000:ℚ) (9910348741469,9910476895117), powerIntervalFromScaled (516308284268424771/500000000000000000:ℚ) (10478617073984,10479321552973)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324)⟩ ![
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (26989107428791,27112305596466), powerIntervalFromScaled (86606406253/54821273600:ℚ) (27098793504838,27222998834842)⟩,⟨powerIntervalFromScaled (141160194821774211/250000000000000000:ℚ) (4344164833743,4349368766996), powerIntervalFromScaled (74699887172266503/125000000000000000:ℚ) (4718953325883,4724044845891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26872416890025,26994545844480), powerIntervalFromScaled (324176316563/205579776000:ℚ) (26990190547457,27113398650497)⟩,⟨powerIntervalFromScaled (138242931352624211/250000000000000000:ℚ) (4213827417120,4219059759655), powerIntervalFromScaled (73329884867954003/125000000000000000:ℚ) (4593240132482,4598374297091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131), powerIntervalFromScaled (347716772371/205579776000:ℚ) (31446668866991,31612373180112)⟩,⟨powerIntervalFromScaled (249400723768274211/250000000000000000:ℚ) (9965052289532,9965102383817), powerIntervalFromScaled (129567066488141503/125000000000000000:ℚ) (10536609254619,10537401260310)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (86606406253/54821273600:ℚ) (27098793504838,27222998834842), powerIntervalFromScaled (325377697933/205579776000:ℚ) (27208720422487,27333937188332)⟩,⟨powerIntervalFromScaled (283278616353456227/500000000000000000:ℚ) (4365689711559,4370888408400), powerIntervalFromScaled (149912051948265509/250000000000000000:ℚ) (4742575123275,4747658089833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324176316563/205579776000:ℚ) (26990190547457,27113398650497), powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377)⟩,⟨powerIntervalFromScaled (277848468484406227/500000000000000000:ℚ) (4244154794647,4249381037010), powerIntervalFromScaled (147377003024390509/250000000000000000:ℚ) (4626044045181,4631167552833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (31446668866991,31612373180112), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876)⟩,⟨powerIntervalFromScaled (500672384461106227/500000000000000000:ℚ) (10019594199179,10019622402873), powerIntervalFromScaled (260110221561865509/250000000000000000:ℚ) (10594470146950,10595349939308)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (27208720422487,27333937188332), powerIntervalFromScaled (217723364601/137053184000:ℚ) (27429297104539,27556549586524)⟩,⟨powerIntervalFromScaled (559313935124686627/1000000000000000000:ℚ) (4284511827850,4289729470549), powerIntervalFromScaled (612820320898348127/1000000000000000000:ℚ) (4895302803076,4900326427549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402)⟩,⟨powerIntervalFromScaled (549266196611286627/1000000000000000000:ℚ) (4172700531436,4177940645367), powerIntervalFromScaled (604331377186148127/1000000000000000000:ℚ) (4796700921762,4801763653911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638)⟩,⟨powerIntervalFromScaled (995931044919386627/1000000000000000000:ℚ) (9940700950728,9940785846533), powerIntervalFromScaled (1057336232809748127/1000000000000000000:ℚ) (10845993297176,10847259958278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (217723364601/137053184000:ℚ) (27429297104539,27556549586524), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27650838117629,27780143481489)⟩,⟨powerIntervalFromScaled (140739956107254879/250000000000000000:ℚ) (4325312551524,4330520945271), powerIntervalFromScaled (616868113103063867/1000000000000000000:ℚ) (4942540845821,4947544721087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166)⟩,⟨powerIntervalFromScaled (138637151403104879/250000000000000000:ℚ) (4231367310797,4236596163349), powerIntervalFromScaled (610045910970763867/1000000000000000000:ℚ) (4863007742903,4868044493073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646)⟩,⟨powerIntervalFromScaled (250812136644829879/250000000000000000:ℚ) (10047354086629,10047422342063), powerIntervalFromScaled (1065124262918763867/1000000000000000000:ℚ) (10962555880220,10964004687312)⟩⟩])

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27650838117629,27780143481489), powerIntervalFromScaled (657999489677/411159552000:ℚ) (27873344102493,28004719561612)⟩,⟨powerIntervalFromScaled (566526100881663511/1000000000000000000:ℚ) (4365339783462,4370538566652), powerIntervalFromScaled (620836102274971391/1000000000000000000:ℚ) (4988985803216,4993969629027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503)⟩,⟨powerIntervalFromScaled (559766622028463511/1000000000000000000:ℚ) (4289571179470,4294787705471), powerIntervalFromScaled (615696148364071391/1000000000000000000:ℚ) (4928849259529,4933858925918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32350162579945,32524853606681)⟩,⟨powerIntervalFromScaled (1010503065204063511/1000000000000000000:ℚ) (10153356022347,10153578230011), powerIntervalFromScaled (1072849506781871391/1000000000000000000:ℚ) (11078563876957,11080195735773)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (657999489677/411159552000:ℚ) (27873344102493,28004719561612), powerIntervalFromScaled (110069031269/68526592000:ℚ) (28096815697932,28230278513225)⟩,⟨powerIntervalFromScaled (285006286922100849/500000000000000000:ℚ) (4404583212907,4409772062185), powerIntervalFromScaled (624724082952969141/1000000000000000000:ℚ) (5034626543341,5039590062260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493)⟩,⟨powerIntervalFromScaled (282460035543650849/500000000000000000:ℚ) (4347299650285,4352502830431), powerIntervalFromScaled (621281900879769141/1000000000000000000:ℚ) (4994212365689,4999193896332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32350162579945,32524853606681), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093)⟩,⟨powerIntervalFromScaled (508847210794700849/500000000000000000:ℚ) (10258778573500,10259155472630), powerIntervalFromScaled (1080511771239769141/1000000000000000000:ℚ) (11194003535173,11195819285721)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (28096815697932,28230278513225), powerIntervalFromScaled (662828885551/411159552000:ℚ) (28321253540831,28456821020624)⟩,⟨powerIntervalFromScaled (114683810830017951/200000000000000000:ℚ) (4443032750604,4448211380093), powerIntervalFromScaled (628531851257488829/1000000000000000000:ℚ) (5079452151705,5084395148341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493), powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477)⟩,⟨powerIntervalFromScaled (114001755884497951/200000000000000000:ℚ) (4404540443232,4409729303611), powerIntervalFromScaled (626802981542788829/1000000000000000000:ℚ) (5059084157419,5064036549714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32872669379842,33052611154819)⟩,⟨powerIntervalFromScaled (204964487593437951/200000000000000000:ℚ) (10363608811080,10364141079623), powerIntervalFromScaled (1088110864676988829/1000000000000000000:ℚ) (11308861253031,11310861670050)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (662828885551/411159552000:ℚ) (28321253540831,28456821020624), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (288372677041437231/500000000000000000:ℚ) (4480678526624,4485846687148), powerIntervalFromScaled (632259204865307491/1000000000000000000:ℚ) (5123451929104,5128374229342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (287516287525687231/500000000000000000:ℚ) (4461281481598,4466455093217), powerIntervalFromScaled (632259204865307491/1000000000000000000:ℚ) (5123451929104,5128374229342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32872669379842,33052611154819), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515943468991987231/500000000000000000:ℚ) (10467833955298,10468522210378), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T17Pack4Fast.wy smallRowParametersB8T17Pack4Fast.wz smallRowParametersB8T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(6959218273129/8000000000000:ℚ),(4603634273129/8000000000000:ℚ),(-1799/50000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (409375663/1284873600:ℚ) (816851171972,826247808014)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309), powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672)⟩,⟨powerIntervalFromScaled (101413345795111771/125000000000000000:ℚ) (7371008060776,7374237255236), powerIntervalFromScaled (451079148623115701/500000000000000000:ℚ) (8605383840893,8607239966107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (816851171972,826247808014), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1151883521644,1163307079646)⟩,⟨powerIntervalFromScaled (95313182070436771/125000000000000000:ℚ) (6733268967593,6737094142268), powerIntervalFromScaled (430766182598665701/500000000000000000:ℚ) (8045993351334,8048505569966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897)⟩,⟨powerIntervalFromScaled (92434005767299271/125000000000000000:ℚ) (6438639784663,6442711497035), powerIntervalFromScaled (422297590631815701/500000000000000000:ℚ) (7816299062812,7819064739971)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672), powerIntervalFromScaled (16410832111/51394944000:ℚ) (820767874830,830191433283)⟩,⟨powerIntervalFromScaled (171733404696267449/200000000000000000:ℚ) (8006988061453,8009543991322), powerIntervalFromScaled (56509613656292401/62500000000000000:ℚ) (8633163996137,8634986150562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1151883521644,1163307079646), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1343033424642,1355402118131)⟩,⟨powerIntervalFromScaled (161229190999307449/200000000000000000:ℚ) (7302712011104,7306008940488), powerIntervalFromScaled (53479070015886151/62500000000000000:ℚ) (7966187783855,7968789144854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897), powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584)⟩,⟨powerIntervalFromScaled (155951330950247449/200000000000000000:ℚ) (6956632147737,6960258045126), powerIntervalFromScaled (52046468346392401/62500000000000000:ℚ) (7656821415134,7659757391311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (820767874830,830191433283), powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067)⟩,⟨powerIntervalFromScaled (217295286759396751/250000000000000000:ℚ) (8150405973601,8152799851220), powerIntervalFromScaled (3570290343991863/3906250000000000:ℚ) (8770567095114,8772219349735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1343033424642,1355402118131), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1550226680279,1563478928918)⟩,⟨powerIntervalFromScaled (203271608763121751/250000000000000000:ℚ) (7394605774799,7397811353990), powerIntervalFromScaled (6732560727193101/7812500000000000:ℚ) (8049200557781,8051709170175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972)⟩,⟨powerIntervalFromScaled (195774030061771751/250000000000000000:ℚ) (7000134585387,7003720463785), powerIntervalFromScaled (13054504721914327/15625000000000000:ℚ) (7693663820236,7696560873690)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509)⟩,⟨powerIntervalFromScaled (175102977676618207/200000000000000000:ℚ) (8237186881580,8239480940947), powerIntervalFromScaled (919705945182057037/1000000000000000000:ℚ) (8850630712030,8852182540832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1550226680279,1563478928918), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1773664348825,1787727198096)⟩,⟨powerIntervalFromScaled (163200217484878207/200000000000000000:ℚ) (7433304119517,7436470737904), powerIntervalFromScaled (863884275440357037/1000000000000000000:ℚ) (8078053914510,8080530001367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476)⟩,⟨powerIntervalFromScaled (156432419237278207/200000000000000000:ℚ) (6987958682955,6991555801461), powerIntervalFromScaled (833999380409757037/1000000000000000000:ℚ) (7673671751385,7676589957247)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1282259738739,1294342391444)⟩,⟨powerIntervalFromScaled (888304850335033409/1000000000000000000:ℚ) (8413305051725,8415392517580), powerIntervalFromScaled (911342506527251489/1000000000000000000:ℚ) (8733472567420,8735170995910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1773664348825,1787727198096), powerIntervalFromScaled (96107799229/205579776000:ℚ) (1891534880555,1905972243703)⟩,⟨powerIntervalFromScaled (827141865109133409/1000000000000000000:ℚ) (7581805947699,7584820387821), powerIntervalFromScaled (852077346992051489/1000000000000000000:ℚ) (7917510744912,7920165915582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493)⟩,⟨powerIntervalFromScaled (791284900330133409/1000000000000000000:ℚ) (7107168042843,7110653812400), powerIntervalFromScaled (818336740066351489/1000000000000000000:ℚ) (7464360791617,7467495933597)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1282259738739,1294342391444), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316)⟩,⟨powerIntervalFromScaled (888280884223676779/1000000000000000000:ℚ) (8412973943389,8415061802643), powerIntervalFromScaled (911174074932616351/1000000000000000000:ℚ) (8731118162754,8732819514302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96107799229/205579776000:ℚ) (1891534880555,1905972243703), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2013537402871,2028326980191)⟩,⟨powerIntervalFromScaled (825510143836176779/1000000000000000000:ℚ) (7559998107872,7563035159070), powerIntervalFromScaled (850246560751016351/1000000000000000000:ℚ) (7892707771291,7895390195305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511)⟩,⟨powerIntervalFromScaled (787572388504176779/1000000000000000000:ℚ) (7058579464790,7062110968158), powerIntervalFromScaled (814483426236216351/1000000000000000000:ℚ) (7413145942418,7416332891856)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1498406433442,1511450321432)⟩,⟨powerIntervalFromScaled (443611037847870491/500000000000000000:ℚ) (8398349864824,8400455080707), powerIntervalFromScaled (181995276915009509/200000000000000000:ℚ) (8714382122592,8716104226142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2013537402871,2028326980191), powerIntervalFromScaled (101672834347/205579776000:ℚ) (2139694385918,2154812577185)⟩,⟨powerIntervalFromScaled (411442925060220491/500000000000000000:ℚ) (7524966071279,7528039255810), powerIntervalFromScaled (169485472559609509/200000000000000000:ℚ) (7854561970503,7857286090561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2539685395191,2555629080981)⟩,⟨powerIntervalFromScaled (391402099870420491/500000000000000000:ℚ) (6996328404611,6999917799927), powerIntervalFromScaled (161915633200369509/200000000000000000:ℚ) (7348110213757,7351362219505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1498406433442,1511450321432), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712)⟩,⟨powerIntervalFromScaled (55320663781458959/62500000000000000:ℚ) (8369486574192,8371625939317), powerIntervalFromScaled (907751881977927123/1000000000000000000:ℚ) (8683324633267,8685085124619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101672834347/205579776000:ℚ) (2139694385918,2154812577185), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2270027793296,2285449721259)⟩,⟨powerIntervalFromScaled (51204498990540209/62500000000000000:ℚ) (7476807938937,7479930413471), powerIntervalFromScaled (843623086730327123/1000000000000000000:ℚ) (7803179571054,7805959435423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2539685395191,2555629080981), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602)⟩,⟨powerIntervalFromScaled (48561440763396459/62500000000000000:ℚ) (6920565969914,6924224749696), powerIntervalFromScaled (803623985803027123/1000000000000000000:ℚ) (7269410112697,7272739738590)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1732961303082,1746886606141)⟩,⟨powerIntervalFromScaled (55125562913364127/62500000000000000:ℚ) (8326464672513,8328654673330), powerIntervalFromScaled (904503346111428227/1000000000000000000:ℚ) (8638032755242,8639848942720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2270027793296,2285449721259), powerIntervalFromScaled (21447573893/41115955200:ℚ) (2404559106891,2420258639740)⟩,⟨powerIntervalFromScaled (50916987703370377/62500000000000000:ℚ) (7415647104745,7418831535839), powerIntervalFromScaled (838837360223828227/1000000000000000000:ℚ) (7738692056979,7741541196132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602), powerIntervalFromScaled (19313605097/34263296000:ℚ) (2849475438398,2865857392596)⟩,⟨powerIntervalFromScaled (48131995498020377/62500000000000000:ℚ) (6831472615087,6835211464650), powerIntervalFromScaled (796624212253728227/1000000000000000000:ℚ) (7177231314965,7180650299586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1732961303082,1746886606141), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358)⟩,⟨powerIntervalFromScaled (438930015145058089/500000000000000000:ℚ) (8269391765445,8271648447349), powerIntervalFromScaled (900233908029885881/1000000000000000000:ℚ) (8578620616772,8580509347592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21447573893/41115955200:ℚ) (2404559106891,2420258639740), powerIntervalFromScaled (404486717/755808000:ℚ) (2543309349868,2559259122747)⟩,⟨powerIntervalFromScaled (404544421775608089/500000000000000000:ℚ) (7341632489945,7344890930370), powerIntervalFromScaled (833074127648985881/1000000000000000000:ℚ) (7661256430121,7664187734297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19313605097/34263296000:ℚ) (2849475438398,2865857392596), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054)⟩,⟨powerIntervalFromScaled (381097045660258089/500000000000000000:ℚ) (6729258610126,6733087266604), powerIntervalFromScaled (788582494498285881/1000000000000000000:ℚ) (7071789139001,7075308256167)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222)⟩,⟨powerIntervalFromScaled (859285396425331759/1000000000000000000:ℚ) (8015400796683,8017947321836), powerIntervalFromScaled (180308209413455327/200000000000000000:ℚ) (8596796648673,8598663248678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2543309349868,2559259122747), powerIntervalFromScaled (57792711071/102789888000:ℚ) (2833548549476,2849911877966)⟩,⟨powerIntervalFromScaled (787782805650931759/1000000000000000000:ℚ) (7061330557277,7064859483972), powerIntervalFromScaled (166586329784735327/200000000000000000:ℚ) (7659345169277,7662278487294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3350714421976,3367485522169)⟩,⟨powerIntervalFromScaled (736025441230631759/1000000000000000000:ℚ) (6394910780289,6399017456311), powerIntervalFromScaled (157219360564195327/200000000000000000:ℚ) (7039296440131,7042845960758)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569)⟩,⟨powerIntervalFromScaled (211233779055818289/250000000000000000:ℚ) (7820888496631,7823649203389), powerIntervalFromScaled (886863809010929659/1000000000000000000:ℚ) (8393403359881,8395514438275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57792711071/102789888000:ℚ) (2833548549476,2849911877966), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3140905177068,3157558305360)⟩,⟨powerIntervalFromScaled (192721908561043289/250000000000000000:ℚ) (6841512499567,6845242409045), powerIntervalFromScaled (815490678265929659/1000000000000000000:ℚ) (7426522741845,7429696208529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3350714421976,3367485522169), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002)⟩,⟨powerIntervalFromScaled (178502199194993289/250000000000000000:ℚ) (6117797600850,6122115745248), powerIntervalFromScaled (763774091015929659/1000000000000000000:ℚ) (6749616634497,6753427580646)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605)⟩,⟨powerIntervalFromScaled (79447623253685459/100000000000000000:ℚ) (7149019212712,7152465207898), powerIntervalFromScaled (875681758121574121/1000000000000000000:ℚ) (8239477129931,8241768537158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3140905177068,3157558305360), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3807579761626,3824404798732)⟩,⟨powerIntervalFromScaled (71591813972415459/100000000000000000:ℚ) (6141676388042,6145977007986), powerIntervalFromScaled (801730249228574121/1000000000000000000:ℚ) (7244435337815,7247789340918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385)⟩,⟨powerIntervalFromScaled (64801185165885459/100000000000000000:ℚ) (5310716385581,5315544590956), powerIntervalFromScaled (744869664261174121/1000000000000000000:ℚ) (6507310356100,6511326303837)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (412731723183612769/500000000000000000:ℚ) (7559374290297,7562411986963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3807579761626,3824404798732), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920)⟩,⟨powerIntervalFromScaled (1130404339112847/1953125000000000:ℚ) (4503607723576,4508769284951), powerIntervalFromScaled (373466011918812769/500000000000000000:ℚ) (6533608906709,6537603222507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (339494097531562769/500000000000000000:ℚ) (5685056737297,5689668758394)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598)⟩,⟨powerIntervalFromScaled (1416458945701/5000000000000:ℚ) (1588419368468,1592621301592), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9318638029248,9321641268003)⟩,⟨powerIntervalFromScaled (1955258731997/10000000000000:ℚ) (924844166650,928011160990), powerIntervalFromScaled (647331390761168241/1000000000000000000:ℚ) (5302583599838,5307416091006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286)⟩,⟨powerIntervalFromScaled (191630744857/5000000000000:ℚ) (85846448246,86434939231), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66600060070525729/125000000000000000:ℚ) (3991494442494,3996761787140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9318638029248,9321641268003), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14473923679635,14498494648168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55585004068388229/125000000000000000:ℚ) (3066207820039,3071416998227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (508113659957885881/1000000000000000000:ℚ) (3724607692253,3729893467916)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (317845356701602759/1000000000000000000:ℚ) (1878773941578,1883289922364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14473923679635,14498494648168), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17513782376727,17558862206786)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (381061344211002759/1000000000000000000:ℚ) (2447883351216,2452835161637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130)⟩,⟨powerIntervalFromScaled (76729793086858537/500000000000000000:ℚ) (649526366766,652081374648), powerIntervalFromScaled (669624516245402759/1000000000000000000:ℚ) (5571055275181,5575736990083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516889062078497333/1000000000000000000:ℚ) (3818811599239,3824093907228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17513782376727,17558862206786), powerIntervalFromScaled (720253777/513949440:ℚ) (20869498881299,20940047976780)⟩,⟨powerIntervalFromScaled (10686893077610057/500000000000000000:ℚ) (36624528126,36920727886), powerIntervalFromScaled (563442906487997333/1000000000000000000:ℚ) (4330727783703,4335934908245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219)⟩,⟨powerIntervalFromScaled (153889914569560057/500000000000000000:ℚ) (1792618736566,1797048752548), powerIntervalFromScaled (905320684231897333/1000000000000000000:ℚ) (8649421268602,8651223483431)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429)⟩,⟨powerIntervalFromScaled (12245698890985683/62500000000000000:ℚ) (927642037195,930814575091), powerIntervalFromScaled (510387930604401391/1000000000000000000:ℚ) (3748950893537,3754236097492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20869498881299,20940047976780), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22667255735761,22752504808396)⟩,⟨powerIntervalFromScaled (15132417851016933/62500000000000000:ℚ) (1263201071544,1266959390068), powerIntervalFromScaled (546976290001101391/1000000000000000000:ℚ) (4147348838950,4152593453807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347)⟩,⟨powerIntervalFromScaled (36323049198966933/62500000000000000:ℚ) (4530895670924,4536049160356), powerIntervalFromScaled (917358625596201391/1000000000000000000:ℚ) (8817699049438,8819292311546)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23287074554932,23377547443974)⟩,⟨powerIntervalFromScaled (8102776797808559/25000000000000000:ℚ) (1933042989975,1937610187570), powerIntervalFromScaled (247205532222939859/500000000000000000:ℚ) (3578999674868,3584284047262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22667255735761,22752504808396), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23596351707530,23689459846584)⟩,⟨powerIntervalFromScaled (9009930933133559/25000000000000000:ℚ) (2256681107893,2261510221949), powerIntervalFromScaled (262801152353439859/500000000000000000:ℚ) (3913076962825,3918352460608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354)⟩,⟨powerIntervalFromScaled (18189432277791059/25000000000000000:ℚ) (6288121735167,6292311985514), powerIntervalFromScaled (455351266291939859/500000000000000000:ℚ) (8724527815732,8726237344535)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23287074554932,23377547443974), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762)⟩,⟨powerIntervalFromScaled (358134474595493181/1000000000000000000:ℚ) (2236042907510,2240857419594), powerIntervalFromScaled (267088615999517129/500000000000000000:ℚ) (4006548524497,4011814049528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23596351707530,23689459846584), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24545682395473,24646995573958)⟩,⟨powerIntervalFromScaled (389062189855293181/1000000000000000000:ℚ) (2523215595922,2528209757451), powerIntervalFromScaled (279846498509317129/500000000000000000:ℚ) (4288748198543,4293964906776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586)⟩,⟨powerIntervalFromScaled (770762722240293181/1000000000000000000:ℚ) (6839895463501,6843626814309), powerIntervalFromScaled (479911465640717129/500000000000000000:ℚ) (9419371183272,9420180264668)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25321434466354,25429578910287)⟩,⟨powerIntervalFromScaled (391689605897256541/1000000000000000000:ℚ) (2548110253042,2553117694954), powerIntervalFromScaled (143377418097857311/250000000000000000:ℚ) (4444057008665,4449235359360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24545682395473,24646995573958), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25515313811057,25625182867032)⟩,⟨powerIntervalFromScaled (416985055130456541/1000000000000000000:ℚ) (2791668421904,2796787864654), powerIntervalFromScaled (148267517016482311/250000000000000000:ℚ) (4666875252808,4671985029484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783)⟩,⟨powerIntervalFromScaled (813511036412556541/1000000000000000000:ℚ) (7400239327039,7403439252502), powerIntervalFromScaled (252135639510257311/250000000000000000:ℚ) (10124675008495,10124855403236)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25321434466354,25429578910287), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218)⟩,⟨powerIntervalFromScaled (42476697310122663/100000000000000000:ℚ) (2867990361293,2873138487461), powerIntervalFromScaled (612397607199553797/1000000000000000000:ℚ) (4890377934691,4895403580592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25515313811057,25625182867032), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26505311002098,26624091580177)⟩,⟨powerIntervalFromScaled (44415490757152663/100000000000000000:ℚ) (3060927386397,3066135182262), powerIntervalFromScaled (625721232395453797/1000000000000000000:ℚ) (5046353054070,5051311259418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688)⟩,⟨powerIntervalFromScaled (85581226701422663/100000000000000000:ℚ) (7968186196503,7970785339237), powerIntervalFromScaled (1056850148246553797/1000000000000000000:ℚ) (10838731083476,10839986455818)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218), powerIntervalFromScaled (161861254817/102789888000:ℚ) (26907891753698,27030345509893)⟩,⟨powerIntervalFromScaled (247002607561206227/500000000000000000:ℚ) (3574714908522,3579999112443), powerIntervalFromScaled (298145074315348209/500000000000000000:ℚ) (4703883414507,4708980302702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26505311002098,26624091580177), powerIntervalFromScaled (324274239067/205579776000:ℚ) (27007966834941,27131338027272)⟩,⟨powerIntervalFromScaled (253604491216456227/500000000000000000:ℚ) (3714938133648,3720224073093), powerIntervalFromScaled (303194700184298209/500000000000000000:ℚ) (4820547565249,4825601103768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145)⟩,⟨powerIntervalFromScaled (467152297389406227/500000000000000000:ℚ) (9056306083231,9057595189117), powerIntervalFromScaled (522732272827948209/500000000000000000:ℚ) (10669064621750,10670058260205)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (161861254817/102789888000:ℚ) (26907891753698,27030345509893), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490)⟩,⟨powerIntervalFromScaled (127704822336229879/250000000000000000:ℚ) (3753573668464,3758858738163), powerIntervalFromScaled (614740443794948127/1000000000000000000:ℚ) (4917692997628,4922707342421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (27007966834941,27131338027272), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27515738083445,27643790577987)⟩,⟨powerIntervalFromScaled (130206699367304879/250000000000000000:ℚ) (3861322976988,3866602622479), powerIntervalFromScaled (621544420044648127/1000000000000000000:ℚ) (4997290956920,5002271131970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809)⟩,⟨powerIntervalFromScaled (238939226542954879/250000000000000000:ℚ) (9361221282425,9362108616580), powerIntervalFromScaled (1068644638826848127/1000000000000000000:ℚ) (11015372979789,11016904910091)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490), powerIntervalFromScaled (3231915337/2015488000:ℚ) (27994574706644,28127081505715)⟩,⟨powerIntervalFromScaled (263755199925400849/500000000000000000:ℚ) (3933816210820,3939089769943), powerIntervalFromScaled (633072296685271391/1000000000000000000:ℚ) (5133065965737,5137983671414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27515738083445,27643790577987), powerIntervalFromScaled (65967854837/41115955200:ℚ) (28028632620977,28161457690795)⟩,⟨powerIntervalFromScaled (267125985969700849/500000000000000000:ℚ) (4007366277869,4012631701728), powerIntervalFromScaled (636509915193271391/1000000000000000000:ℚ) (5173775099240,5178673064143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663)⟩,⟨powerIntervalFromScaled (488546822168450849/500000000000000000:ℚ) (9667624218513,9668093472405), powerIntervalFromScaled (1091714175280071391/1000000000000000000:ℚ) (11363452375947,11365541153854)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (27994574706644,28127081505715), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (272038735332087231/500000000000000000:ℚ) (4115325610414,4120575592475), powerIntervalFromScaled (651284525803188829/1000000000000000000:ℚ) (5349885690171,5354693004355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (28028632620977,28161457690795), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (273741631048737231/500000000000000000:ℚ) (4152957368936,4158201007175), powerIntervalFromScaled (651284525803188829/1000000000000000000:ℚ) (5349885690171,5354693004355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (499156840050537231/500000000000000000:ℚ) (9975410905546,9975446170018), powerIntervalFromScaled (1114671917934688829/1000000000000000000:ℚ) (11713195661135,11715859417331)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406)⟩,⟨powerIntervalFromScaled (157364845170960057/500000000000000000:ℚ) (1851969856980,1856459713958), powerIntervalFromScaled (588436695394297333/1000000000000000000:ℚ) (4613785824458,4618913353621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (728787751444,737555434566), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1318040716237,1330293338385)⟩,⟨powerIntervalFromScaled (196173107322010057/500000000000000000:ℚ) (2554343586423,2559354298755), powerIntervalFromScaled (651939333665597333/1000000000000000000:ℚ) (5357733678938,5362536757759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807), powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315)⟩,⟨powerIntervalFromScaled (188067736675510057/500000000000000000:ℚ) (2401862259462,2406786564629), powerIntervalFromScaled (644172470841397333/1000000000000000000:ℚ) (5264879956737,5269732082558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (211108443672308537/500000000000000000:ℚ) (2842908873506,2848047899210), powerIntervalFromScaled (671408934283202759/1000000000000000000:ℚ) (5592724260851,5597392984222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1318040716237,1330293338385), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (255700894640158537/500000000000000000:ℚ) (3759819031829,3765103907169), powerIntervalFromScaled (748751051908702759/1000000000000000000:ℚ) (6556832236464,6560807323561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (241776414525058537/500000000000000000:ℚ) (3464921796287,3470199142431), powerIntervalFromScaled (732611605180402759/1000000000000000000:ℚ) (6351690029141,6355830840865)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3242694058690,3259412163280)⟩,⟨powerIntervalFromScaled (69111868525011771/125000000000000000:ℚ) (4212973996871,4218206506544), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (17606697611/34263296000:ℚ) (2326798635266,2342342037848)⟩,⟨powerIntervalFromScaled (80575245092911771/125000000000000000:ℚ) (5270001210490,5274850692035), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404)⟩,⟨powerIntervalFromScaled (76664758710961771/125000000000000000:ℚ) (4901103873356,4906125107641), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3242694058690,3259412163280), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372)⟩,⟨powerIntervalFromScaled (279606659329599461/500000000000000000:ℚ) (4283387566010,4288605455691), powerIntervalFromScaled (309474038262765701/500000000000000000:ℚ) (4966869595965,4971863046700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17606697611/34263296000:ℚ) (2326798635266,2342342037848), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2566105347170,2582092869869)⟩,⟨powerIntervalFromScaled (326643833304749461/500000000000000000:ℚ) (5373905077989,5378699377516), powerIntervalFromScaled (355268809433965701/500000000000000000:ℚ) (6074461074790,6078810681563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444)⟩,⟨powerIntervalFromScaled (309177277625999461/500000000000000000:ℚ) (4959923513857,4964919958375), powerIntervalFromScaled (339654802658565701/500000000000000000:ℚ) (5688982735342,5693592297499)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641)⟩,⟨powerIntervalFromScaled (112389709449107449/200000000000000000:ℚ) (4313983282228,4319194299795), powerIntervalFromScaled (38765736969448651/62500000000000000:ℚ) (4982137924768,4987124745830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2566105347170,2582092869869), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2818192772735,2834537755917)⟩,⟨powerIntervalFromScaled (131646478243587449/200000000000000000:ℚ) (5433341208320,5438102642106), powerIntervalFromScaled (44640183606348651/62500000000000000:ℚ) (6120724260051,6125040263776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819)⟩,⟨powerIntervalFromScaled (123886770205547449/200000000000000000:ℚ) (4972556973271,4977547962348), powerIntervalFromScaled (42459781463792401/62500000000000000:ℚ) (5689555662810,5694164865805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3922038078427,3938836160631)⟩,⟨powerIntervalFromScaled (143887677970296751/250000000000000000:ℚ) (4467146535356,4472318511481), powerIntervalFromScaled (605707652872456399/1000000000000000000:ℚ) (4812643929363,4817700533783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2818192772735,2834537755917), powerIntervalFromScaled (117713675351/205579776000:ℚ) (2949062002913,2965551280027)⟩,⟨powerIntervalFromScaled (168219799985396751/250000000000000000:ℚ) (5610598218155,5615256134587), powerIntervalFromScaled (701943082407756399/1000000000000000000:ℚ) (5967579070887,5972004371147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897)⟩,⟨powerIntervalFromScaled (158016571963646751/250000000000000000:ℚ) (5121171701181,5126095087347), powerIntervalFromScaled (663179672036156399/1000000000000000000:ℚ) (5493013391035,5497740889902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3922038078427,3938836160631), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957)⟩,⟨powerIntervalFromScaled (287046485163295613/500000000000000000:ℚ) (4450651802429,4455828349959), powerIntervalFromScaled (18870853365694279/31250000000000000:ℚ) (4791328815097,4796393594907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117713675351/205579776000:ℚ) (2949062002913,2965551280027), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3083165265877,3099774866528)⟩,⟨powerIntervalFromScaled (336212781984745613/500000000000000000:ℚ) (5605081471872,5609742732565), powerIntervalFromScaled (21911403601675529/31250000000000000:ℚ) (5957931247511,5962363245891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930)⟩,⟨powerIntervalFromScaled (314771770714645613/500000000000000000:ℚ) (5091382908571,5096320347133), powerIntervalFromScaled (10318444383845577/15625000000000000:ℚ) (5459224967882,5463971796753)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530)⟩,⟨powerIntervalFromScaled (114351192136198207/200000000000000000:ℚ) (4424247995617,4429431677979), powerIntervalFromScaled (150287134673580681/250000000000000000:ℚ) (4759894186546,4764970774523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3083165265877,3099774866528), powerIntervalFromScaled (4901722849/8223191040:ℚ) (3220515063623,3237220270446)⟩,⟨powerIntervalFromScaled (134210356037878207/200000000000000000:ℚ) (5588385061972,5593056396550), powerIntervalFromScaled (174866962795830681/250000000000000000:ℚ) (5936907849367,5941354365802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332)⟩,⟨powerIntervalFromScaled (125209137720158207/200000000000000000:ℚ) (5050170519324,5055126986441), powerIntervalFromScaled (164151735227405681/250000000000000000:ℚ) (5413780440521,5418552794122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038)⟩,⟨powerIntervalFromScaled (568543238496619711/1000000000000000000:ℚ) (4388031041440,4393224142129), powerIntervalFromScaled (597555254511957037/1000000000000000000:ℚ) (4718448318177,4723540019198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4901722849/8223191040:ℚ) (3220515063623,3237220270446), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3361123696198,3377899054596)⟩,⟨powerIntervalFromScaled (668761071040819711/1000000000000000000:ℚ) (5560579575466,5565267527680), powerIntervalFromScaled (696855437105957037/1000000000000000000:ℚ) (5904590721562,5909059346671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141)⟩,⟨powerIntervalFromScaled (621575735686319711/1000000000000000000:ℚ) (4997658238733,5002638251876), powerIntervalFromScaled (651862485074157037/1000000000000000000:ℚ) (5356812447535,5361616024377)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180)⟩,⟨powerIntervalFromScaled (564458522461433409/1000000000000000000:ℚ) (4342119536992,4347323959856), powerIntervalFromScaled (593091547648351489/1000000000000000000:ℚ) (4667121811465,4672231503664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3361123696198,3377899054596), powerIntervalFromScaled (42457489033/68526592000:ℚ) (3505003268846,3521822596422)⟩,⟨powerIntervalFromScaled (665556829837233409/1000000000000000000:ℚ) (5521758552992,5526469372168), powerIntervalFromScaled (693331412254751489/1000000000000000000:ℚ) (5861084414922,5865582402310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141), powerIntervalFromScaled (33820147243/51394944000:ℚ) (3999251000653,4016022258372)⟩,⟨powerIntervalFromScaled (616136863642233409/1000000000000000000:ℚ) (4933996555216,4939004050852), powerIntervalFromScaled (646150581520951489/1000000000000000000:ℚ) (5288480017775,5293319898753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763)⟩,⟨powerIntervalFromScaled (559505706378976779/1000000000000000000:ℚ) (4286654886175,4291872056905), powerIntervalFromScaled (587761708537916351/1000000000000000000:ℚ) (4606067743556,4611197780787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42457489033/68526592000:ℚ) (3505003268846,3521822596422), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3652165698772,3669002094471)⟩,⟨powerIntervalFromScaled (661442632408176779/1000000000000000000:ℚ) (5472038548863,5476778082444), powerIntervalFromScaled (688899721921916351/1000000000000000000:ℚ) (5806516263685,5811050423411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (3999251000653,4016022258372), powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902)⟩,⟨powerIntervalFromScaled (609732439565076779/1000000000000000000:ℚ) (4859363059521,4864401271707), powerIntervalFromScaled (639474948741216351/1000000000000000000:ℚ) (5208968884435,5213849412432)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662)⟩,⟨powerIntervalFromScaled (276844436386370491/500000000000000000:ℚ) (4221801522740,4227032291603), powerIntervalFromScaled (116314048331489509/200000000000000000:ℚ) (4535461897970,4540614013603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3652165698772,3669002094471), powerIntervalFromScaled (132201862973/205579776000:ℚ) (3802622721546,3819448574517)⟩,⟨powerIntervalFromScaled (328211125193620491/500000000000000000:ℚ) (5411559267524,5416332854691), powerIntervalFromScaled (136712906641589509/200000000000000000:ℚ) (5741036536819,5745613130049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4343440096954,4360010779937)⟩,⟨powerIntervalFromScaled (301183014922620491/500000000000000000:ℚ) (4773962873208,4779034213116), powerIntervalFromScaled (126367906171389509/200000000000000000:ℚ) (5118491901721,5123416562242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4830706413189,4846782350662), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652)⟩,⟨powerIntervalFromScaled (34188269275583959/62500000000000000:ℚ) (4147747224673,4152991770518), powerIntervalFromScaled (574521884003227123/1000000000000000000:ℚ) (4455503082117,4460678294242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132201862973/205579776000:ℚ) (3802622721546,3819448574517), powerIntervalFromScaled (263954041/403097600:ℚ) (3956385897173,3973172895368)⟩,⟨powerIntervalFromScaled (40656229152358959/62500000000000000:ℚ) (5340483779219,5345296145624), powerIntervalFromScaled (677330253167527123/1000000000000000000:ℚ) (5664818666371,5669443301238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4343440096954,4360010779937), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079)⟩,⟨powerIntervalFromScaled (37127588454165209/62500000000000000:ℚ) (4678029194477,4683135130872), powerIntervalFromScaled (623248515626727123/1000000000000000000:ℚ) (5017289571889,5022260874768)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (32673823547632877/62500000000000000:ℚ) (3882477130485,3887755200221), powerIntervalFromScaled (574311525212585881/1000000000000000000:ℚ) (4453123586063,4458299454136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (3956385897173,3973172895368), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681)⟩,⟨powerIntervalFromScaled (39227993622489127/62500000000000000:ℚ) (5069034990527,5073982807224), powerIntervalFromScaled (677891448620785881/1000000000000000000:ℚ) (5671666493976,5676286872398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (621396254123785881/1000000000000000000:ℚ) (4995553325470,5000534265984)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585)⟩,⟨powerIntervalFromScaled (469176702889031759/1000000000000000000:ℚ) (3315685557299,3320945538936), powerIntervalFromScaled (566463718462829659/1000000000000000000:ℚ) (4364638618836,4369837574924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4949020794285,4964941865733)⟩,⟨powerIntervalFromScaled (576279806874231759/1000000000000000000:ℚ) (4475403634148,4480573289014), powerIntervalFromScaled (671457922864229659/1000000000000000000:ℚ) (5593319524066,5597987888848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5670808375332,5685515932736)⟩,⟨powerIntervalFromScaled (504222400173931759/1000000000000000000:ℚ) (3683072525473,3688358748349), powerIntervalFromScaled (609964803172829659/1000000000000000000:ℚ) (4862064632721,4867101761583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814)⟩,⟨powerIntervalFromScaled (42043222071595459/100000000000000000:ℚ) (2825396963918,2830529447399), powerIntervalFromScaled (513619679764074121/1000000000000000000:ℚ) (3783628344741,3788912342692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4949020794285,4964941865733), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5678284467312,5692977165985)⟩,⟨powerIntervalFromScaled (52906090299885459/100000000000000000:ℚ) (3950694127682,3955965993192), powerIntervalFromScaled (620918687506874121/1000000000000000000:ℚ) (4989953906232,4994937307508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5670808375332,5685515932736), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6516230664244,6528986649039)⟩,⟨powerIntervalFromScaled (44545995469345459/100000000000000000:ℚ) (3074055665641,3079266874130), powerIntervalFromScaled (548739929402174121/1000000000000000000:ℚ) (4166869896949,4172111065677)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (225485668472062769/500000000000000000:ℚ) (3129692464887,3134917246171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5678284467312,5692977165985), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (12010891549014927/31250000000000000:ℚ) (2478747032766,2483716591511), powerIntervalFromScaled (279930776634512769/500000000000000000:ℚ) (4290632394897,4295848685580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6516230664244,6528986649039), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (238033466787912769/500000000000000000:ℚ) (3386954090776,3392223542262)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (796751069/755808000:ℚ) (11218798593429,11224718622995)⟩,⟨powerIntervalFromScaled (10436275401/2000000000000:ℚ) (4682786019,4734620634), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700), powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265511389808185881/1000000000000000000:ℚ) (1445110702704,1449130269719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11218798593429,11224718622995), powerIntervalFromScaled (9834744761/8565824000:ℚ) (13514089887281,13532771309127)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171427169250785881/1000000000000000000:ℚ) (763378713038,766203860523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994)⟩,⟨powerIntervalFromScaled (6797698783258207/200000000000000000:ℚ) (72049499276,72561662917), powerIntervalFromScaled (382962600137485881/1000000000000000000:ℚ) (2465719590323,2470681725309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (8546996014361771/125000000000000000:ℚ) (199735631652,200861151875), powerIntervalFromScaled (3364490134099351/7812500000000000:ℚ) (2926163574231,2931331599488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9834744761/8565824000:ℚ) (13514089887281,13532771309127), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10887327089650529/31250000000000000:ℚ) (2147890756071,2152639785448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (23134073592336771/125000000000000000:ℚ) (853611965502,856633616818), powerIntervalFromScaled (18809069397569279/31250000000000000:ℚ) (4768463119300,4773536517887)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292)⟩,⟨powerIntervalFromScaled (236525167534795661/1000000000000000000:ℚ) (1220857956847,1224550244499), powerIntervalFromScaled (444130615961602759/1000000000000000000:ℚ) (3060683189557,3065890921179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17394637227781,17438864315077)⟩,⟨powerIntervalFromScaled (154827239438195661/1000000000000000000:ℚ) (657987622036,660563637088), powerIntervalFromScaled (369061555040102759/1000000000000000000:ℚ) (2336255186655,2341138084021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405)⟩,⟨powerIntervalFromScaled (406532782375195661/1000000000000000000:ℚ) (2690181704352,2695258348728), powerIntervalFromScaled (645088483472902759/1000000000000000000:ℚ) (5275804416905,5280650893425)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073)⟩,⟨powerIntervalFromScaled (324355727695456299/1000000000000000000:ℚ) (1935171858940,1939741020630), powerIntervalFromScaled (43784003316063311/100000000000000000:ℚ) (2997652450235,3002842657616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17394637227781,17438864315077), powerIntervalFromScaled (134919822691/102789888000:ℚ) (18093113361732,18142392480343)⟩,⟨powerIntervalFromScaled (249826184995056299/1000000000000000000:ℚ) (1322285062567,1326132120928), powerIntervalFromScaled (36669062528763311/100000000000000000:ℚ) (2314394205019,2319262720474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055)⟩,⟨powerIntervalFromScaled (523801701743356299/1000000000000000000:ℚ) (3893537701945,3898814881846), powerIntervalFromScaled (65437428685883311/100000000000000000:ℚ) (5386948740432,5391735907789)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120)⟩,⟨powerIntervalFromScaled (173738690594808537/500000000000000000:ℚ) (2139648253869,2144390897855), powerIntervalFromScaled (46536307027265211/100000000000000000:ℚ) (3276445035499,3281698866879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134919822691/102789888000:ℚ) (18093113361732,18142392480343), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18806497660746,18861065250539)⟩,⟨powerIntervalFromScaled (138425737852308537/500000000000000000:ℚ) (1536019646757,1540157148142), powerIntervalFromScaled (39835089921455211/100000000000000000:ℚ) (2611568915830,2616608637860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055), powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128)⟩,⟨powerIntervalFromScaled (281172680502158537/500000000000000000:ℚ) (4318427645772,4323637639124), powerIntervalFromScaled (69795331017345211/100000000000000000:ℚ) (5918165311588,5922624680934)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899)⟩,⟨powerIntervalFromScaled (369272445220159881/1000000000000000000:ℚ) (2338202811762,2343086976133), powerIntervalFromScaled (491587699099897333/1000000000000000000:ℚ) (3549225385799,3554508434764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18806497660746,18861065250539), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19534837805051,19594933757513)⟩,⟨powerIntervalFromScaled (302764588026759881/1000000000000000000:ℚ) (1750168585136,1754554073221), powerIntervalFromScaled (428931484561297333/1000000000000000000:ℚ) (2909099218843,2914261580629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741)⟩,⟨powerIntervalFromScaled (600033592587159881/1000000000000000000:ℚ) (4747021915987,4752103253448), powerIntervalFromScaled (740715582784097333/1000000000000000000:ℚ) (6454440218312,6458499192451)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748)⟩,⟨powerIntervalFromScaled (414076945654073317/1000000000000000000:ℚ) (2763313490391,2768421517423), powerIntervalFromScaled (481161203038760869/1000000000000000000:ℚ) (3439951711182,3445226805952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19534837805051,19594933757513), powerIntervalFromScaled (281913135067/205579776000:ℚ) (19904631032015,19967582192631)⟩,⟨powerIntervalFromScaled (351902607707473317/1000000000000000000:ℚ) (2179512704442,2184285810881), powerIntervalFromScaled (420765335827060869/1000000000000000000:ℚ) (2828663047888,2833796763334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118)⟩,⟨powerIntervalFromScaled (661204337866773317/1000000000000000000:ℚ) (5469163099024,5473904273466), powerIntervalFromScaled (738739163675760869/1000000000000000000:ℚ) (6429333451987,6433412641055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111)⟩,⟨powerIntervalFromScaled (424453095374774001/1000000000000000000:ℚ) (2864899464890,2870046486647), powerIntervalFromScaled (246392466910073523/500000000000000000:ℚ) (3561841479885,3567125133235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281913135067/205579776000:ℚ) (19904631032015,19967582192631), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20278180792254,20344048409941)⟩,⟨powerIntervalFromScaled (364526644392474001/1000000000000000000:ℚ) (2294497886778,2299353055001), powerIntervalFromScaled (217352255151573523/500000000000000000:ℚ) (2966389384542,2971570196158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312)⟩,⟨powerIntervalFromScaled (679941603617674001/1000000000000000000:ℚ) (5696705024208,5701309738383), powerIntervalFromScaled (379467070870123523/500000000000000000:ℚ) (6687315891299,6691180756718)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989)⟩,⟨powerIntervalFromScaled (434488616898884909/1000000000000000000:ℚ) (2964240591765,2969420740260), powerIntervalFromScaled (126017638056905251/250000000000000000:ℚ) (3681454677592,3686740904328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20278180792254,20344048409941), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20655492857307,20724338601219)⟩,⟨powerIntervalFromScaled (376864309070684909/1000000000000000000:ℚ) (2408654248573,2413582692197), powerIntervalFromScaled (112090201237655251/250000000000000000:ℚ) (3103300314376,3108518835867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732)⟩,⟨powerIntervalFromScaled (698457214058384909/1000000000000000000:ℚ) (5924399084155,5928854188060), powerIntervalFromScaled (194728106350480251/250000000000000000:ℚ) (6945648081509,6949284021805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173)⟩,⟨powerIntervalFromScaled (111045319202179767/250000000000000000:ℚ) (3061192475984,3066400341556), powerIntervalFromScaled (128753906434911213/250000000000000000:ℚ) (3798638201849,3803921536031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20655492857307,20724338601219), powerIntervalFromScaled (144578614439/102789888000:ℚ) (21036572958660,21108458915790)⟩,⟨powerIntervalFromScaled (97228373829729767/250000000000000000:ℚ) (2521809020911,2526802421585), powerIntervalFromScaled (115432980550336213/250000000000000000:ℚ) (3239219022069,3244466395188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402)⟩,⟨powerIntervalFromScaled (179187291551154767/250000000000000000:ℚ) (6152078574555,6156371518731), powerIntervalFromScaled (199667956940636213/250000000000000000:ℚ) (7204157716329,7207550772944)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657)⟩,⟨powerIntervalFromScaled (466787150299933217/1000000000000000000:ℚ) (3291080972635,3296337176432), powerIntervalFromScaled (507419672295342107/1000000000000000000:ℚ) (3717189365823,3722475270360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (21036572958660,21108458915790), powerIntervalFromScaled (193576385231/137053184000:ℚ) (21228527803235,21301957279526)⟩,⟨powerIntervalFromScaled (413930404172533217/1000000000000000000:ℚ) (2761887078156,2766994519907), powerIntervalFromScaled (455369795282242107/1000000000000000000:ℚ) (3174318937853,3179553577999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24601743622505,24703546714750)⟩,⟨powerIntervalFromScaled (748073763784733217/1000000000000000000:ℚ) (6548182346410,6552164609350), powerIntervalFromScaled (795528738804642107/1000000000000000000:ℚ) (7162838727030,7166271511183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664)⟩,⟨powerIntervalFromScaled (235749187092486927/500000000000000000:ℚ) (3339646309209,3344909717802), powerIntervalFromScaled (512509267398797131/1000000000000000000:ℚ) (3771702030589,3776986495008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (193576385231/137053184000:ℚ) (21228527803235,21301957279526), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21421426788352,21496415461174)⟩,⟨powerIntervalFromScaled (209933812818336927/500000000000000000:ℚ) (2819864005828,2824994389900), powerIntervalFromScaled (461707108849797131/1000000000000000000:ℚ) (3238965099610,3244212426575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24601743622505,24703546714750), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730)⟩,⟨powerIntervalFromScaled (378594603781836927/500000000000000000:ℚ) (6664899368430,6668783431314), powerIntervalFromScaled (805101705505397131/1000000000000000000:ℚ) (7288917182304,7292227682230)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854)⟩,⟨powerIntervalFromScaled (119030713588137467/250000000000000000:ℚ) (3387534449897,3392803969596), powerIntervalFromScaled (517512199997506491/1000000000000000000:ℚ) (3825529069278,3830811001559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21421426788352,21496415461174), powerIntervalFromScaled (585558551567/411159552000:ℚ) (21615270619450,21691834217746)⟩,⟨powerIntervalFromScaled (106432944329137467/250000000000000000:ℚ) (2877497785276,2882649278577), powerIntervalFromScaled (467971668386706491/1000000000000000000:ℚ) (3303270435715,3308528544004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512)⟩,⟨powerIntervalFromScaled (191561962610887467/250000000000000000:ℚ) (6781529410545,6785312417204), powerIntervalFromScaled (814618546963306491/1000000000000000000:ℚ) (7414939971268,7418125114476)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080)⟩,⟨powerIntervalFromScaled (240330163301910057/500000000000000000:ℚ) (3434729442069,3440004033137), powerIntervalFromScaled (522428185679828603/1000000000000000000:ℚ) (3878653674867,3883932041687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (585558551567/411159552000:ℚ) (21615270619450,21691834217746), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21810059999579,21888214303719)⟩,⟨powerIntervalFromScaled (215761305213760057/500000000000000000:ℚ) (2934769486667,2939940313857), powerIntervalFromScaled (474163205943728603/1000000000000000000:ℚ) (3367215418373,3372482464661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262)⟩,⟨powerIntervalFromScaled (387624728136010057/500000000000000000:ℚ) (6898053342566,6901732511047), powerIntervalFromScaled (824079008798028603/1000000000000000000:ℚ) (7540887357506,7543944149171)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395)⟩,⟨powerIntervalFromScaled (485110529313289831/1000000000000000000:ℚ) (3481215679529,3486494355329), powerIntervalFromScaled (527256942801001391/1000000000000000000:ℚ) (3931059379623,3936333205514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21810059999579,21888214303719), powerIntervalFromScaled (590387947441/411159552000:ℚ) (22005795629414,22085556471052)⟩,⟨powerIntervalFromScaled (437239878690389831/1000000000000000000:ℚ) (2991660573203,2996849016221), powerIntervalFromScaled (480281456266701391/1000000000000000000:ℚ) (3430780898327,3436055100977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157)⟩,⟨powerIntervalFromScaled (784193791357489831/1000000000000000000:ℚ) (7014452301356,7018024923578), powerIntervalFromScaled (833482839277201391/1000000000000000000:ℚ) (7666739866814,7669665389454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065)⟩,⟨powerIntervalFromScaled (489473203378675209/1000000000000000000:ℚ) (3526977896283,3532259722411), powerIntervalFromScaled (13299954810692987/25000000000000000:ℚ) (3982730049146,3987998415635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (590387947441/411159552000:ℚ) (22005795629414,22085556471052), powerIntervalFromScaled (296401322689/205579776000:ℚ) (22202478207276,22283861469210)⟩,⟨powerIntervalFromScaled (442883338281275209/1000000000000000000:ℚ) (3048152889413,3053357286986), powerIntervalFromScaled (12158153918555487/25000000000000000:ℚ) (3493948094076,3499227732648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414)⟩,⟨powerIntervalFromScaled (793080624419875209/1000000000000000000:ℚ) (7130707684083,7134171125487), powerIntervalFromScaled (21070744731565487/25000000000000000:ℚ) (7792478280728,7795269693875)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581)⟩,⟨powerIntervalFromScaled (15429627880372537/31250000000000000:ℚ) (3572001160661,3577285254066), powerIntervalFromScaled (53665165828588169/100000000000000000:ℚ) (4033649876762,4038911921505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (22202478207276,22283861469210), powerIntervalFromScaled (39681156221/27410636800:ℚ) (22400108429145,22483130045178)⟩,⟨powerIntervalFromScaled (14014148368235037/31250000000000000:ℚ) (3104228650174,3109447397305), powerIntervalFromScaled (49229704734558169/100000000000000000:ℚ) (3556698581740,3561981996475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308)⟩,⟨powerIntervalFromScaled (25059678954441287/31250000000000000:ℚ) (7246801141775,7250152840970), powerIntervalFromScaled (85211961215858169/100000000000000000:ℚ) (7918083630363,7920738170233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672)⟩,⟨powerIntervalFromScaled (248967470745367077/500000000000000000:ℚ) (3616270869765,3621556397859), powerIntervalFromScaled (135304266677166017/250000000000000000:ℚ) (4083803378212,4089058294116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39681156221/27410636800:ℚ) (22400108429145,22483130045178), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22598686988683,22683362943479)⟩,⟨powerIntervalFromScaled (226973934069917077/500000000000000000:ℚ) (3159870430372,3165101977817), powerIntervalFromScaled (124548467647341017/250000000000000000:ℚ) (3619014285499,3624299876795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192)⟩,⟨powerIntervalFromScaled (405340435561917077/500000000000000000:ℚ) (7362714573191,7365952041590), powerIntervalFromScaled (215338015965166017/250000000000000000:ℚ) (8043537190525,8046052169666)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318)⟩,⟨powerIntervalFromScaled (62754187439141471/125000000000000000:ℚ) (3659772744246,3665058924000), powerIntervalFromScaled (545694146586735531/1000000000000000000:ℚ) (4133175386641,4138422420970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22598686988683,22683362943479), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22798214577247,22884560906195)⟩,⟨powerIntervalFromScaled (57421057825916471/125000000000000000:ℚ) (3215061155199,3220304008920), powerIntervalFromScaled (504016371474435531/1000000000000000000:ℚ) (3680877468599,3686163696464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526)⟩,⟨powerIntervalFromScaled (102424229229403971/125000000000000000:ℚ) (7478430118954,7481550940407), powerIntervalFromScaled (870526902707535531/1000000000000000000:ℚ) (8168820474093,8171193281044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756)⟩,⟨powerIntervalFromScaled (126510879187976909/250000000000000000:ℚ) (3702492823364,3707778920401), powerIntervalFromScaled (550082629319126737/1000000000000000000:ℚ) (4181751047858,4186989501332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22798214577247,22884560906195), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22998691883908,23086724672983)⟩,⟨powerIntervalFromScaled (116178574178151909/250000000000000000:ℚ) (3269784090994,3275036811603), powerIntervalFromScaled (509764297441826737/1000000000000000000:ℚ) (3742270724847,3747556108346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890)⟩,⟨powerIntervalFromScaled (207012098143401909/250000000000000000:ℚ) (7593930155965,7596931986382), powerIntervalFromScaled (879643889432526737/1000000000000000000:ℚ) (8293915226644,8296143325576)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500)⟩,⟨powerIntervalFromScaled (254982373005418249/500000000000000000:ℚ) (3744417460340,3749702788007), powerIntervalFromScaled (554382248767190491/1000000000000000000:ℚ) (4229515815866,4234745041753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22998691883908,23086724672983), powerIntervalFromScaled (604876135063/411159552000:ℚ) (23200119595466,23289854981092)⟩,⟨powerIntervalFromScaled (234992569104318249/500000000000000000:ℚ) (3324022836628,3329284038812), powerIntervalFromScaled (515437398326390491/1000000000000000000:ℚ) (3803176970601,3808460087285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009)⟩,⟨powerIntervalFromScaled (418322163710018249/500000000000000000:ℚ) (7709197292058,7712077859027), powerIntervalFromScaled (888702787118090491/1000000000000000000:ℚ) (8418803421326,8420884351681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345)⟩,⟨powerIntervalFromScaled (32112308896398183/62500000000000000:ℚ) (3785533317969,3790817236408), powerIntervalFromScaled (13964818530176873/25000000000000000:ℚ) (4276455448624,4281674851815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (23200119595466,23289854981092), powerIntervalFromScaled (607290833/411159552:ℚ) (23402498396468,23493952565383)⟩,⟨powerIntervalFromScaled (29698797314560683/62500000000000000:ℚ) (3377761315371,3383029667310), powerIntervalFromScaled (13025885657771873/25000000000000000:ℚ) (3863579437184,3868858922505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774)⟩,⟨powerIntervalFromScaled (52823838787398183/62500000000000000:ℚ) (7824214360896,7826971463297), powerIntervalFromScaled (22442584028749373/25000000000000000:ℚ) (8543467253932,8545398630054)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345), powerIntervalFromScaled (612820062527/411159552000:ℚ) (23869495918180,23964947033901)⟩,⟨powerIntervalFromScaled (525120057313118179/1000000000000000000:ℚ) (3907840835154,3913116797480), powerIntervalFromScaled (276575511719289859/500000000000000000:ℚ) (4215820623429,4221052574639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23402498396468,23493952565383), powerIntervalFromScaled (1216996363937/822319104000:ℚ) (23504044668819,23596364315091)⟩,⟨powerIntervalFromScaled (487881119573618179/1000000000000000000:ℚ) (3510255979256,3515536753673), powerIntervalFromScaled (258146375778789859/500000000000000000:ℚ) (3812386807774,3817669459228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774), powerIntervalFromScaled (325628606513/205579776000:ℚ) (27254480831329,27380119244533)⟩,⟨powerIntervalFromScaled (861239650740818179/1000000000000000000:ℚ) (8042005958503,8044522658070), powerIntervalFromScaled (447334122250889859/500000000000000000:ℚ) (8501364528558,8503346707317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (612820062527/411159552000:ℚ) (23869495918180,23964947033901), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384)⟩,⟨powerIntervalFromScaled (65875084679707947/125000000000000000:ℚ) (3928272620612,3933546713345), powerIntervalFromScaled (34697329797875723/62500000000000000:ℚ) (4238143784391,4243371260624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1216996363937/822319104000:ℚ) (23504044668819,23596364315091), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23605828969223,23699018158343)⟩,⟨powerIntervalFromScaled (61306944062695447/125000000000000000:ℚ) (3537308128799,3542590547714), powerIntervalFromScaled (32437597960119473/62500000000000000:ℚ) (3841599584417,3846880549205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (27254480831329,27380119244533), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263)⟩,⟨powerIntervalFromScaled (108187396094070447/125000000000000000:ℚ) (8100090877430,8102542023081), powerIntervalFromScaled (56193050665869473/62500000000000000:ℚ) (8562707751317,8564615812021)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384), powerIntervalFromScaled (615050850653/411159552000:ℚ) (24059322503601,24156410441291)⟩,⟨powerIntervalFromScaled (105771785027580499/200000000000000000:ℚ) (3948494221798,3953766313935), powerIntervalFromScaled (557141078909510239/1000000000000000000:ℚ) (4260253553099,4265476430741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23605828969223,23699018158343), powerIntervalFromScaled (1221825759811/822319104000:ℚ) (23707851382622,23801914186332)⟩,⟨powerIntervalFromScaled (98602214960780499/200000000000000000:ℚ) (3564226064699,3569509825068), powerIntervalFromScaled (521691453413610239/1000000000000000000:ℚ) (3870677508699,3875956477847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263), powerIntervalFromScaled (108975970129/68526592000:ℚ) (27492112348542,27619946061538)⟩,⟨powerIntervalFromScaled (173948775804720499/200000000000000000:ℚ) (8158104465355,8160489541277), powerIntervalFromScaled (903494640934210239/1000000000000000000:ℚ) (8623984304783,8625817698739)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (615050850653/411159552000:ℚ) (24059322503601,24156410441291), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013)⟩,⟨powerIntervalFromScaled (265347385266097933/500000000000000000:ℚ) (3968504071252,3973774037374), powerIntervalFromScaled (34943899866128077/62500000000000000:ℚ) (4282148273769,4287366435211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1221825759811/822319104000:ℚ) (23707851382622,23801914186332), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23810111993820,23905052490105)⟩,⟨powerIntervalFromScaled (247773829217147933/500000000000000000:ℚ) (3591007885379,3596292690701), powerIntervalFromScaled (32772648729203077/62500000000000000:ℚ) (3899618605985,3904895277443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (27492112348542,27619946061538), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757)⟩,⟨powerIntervalFromScaled (436986877513147933/500000000000000000:ℚ) (8216044651155,8218363150359), powerIntervalFromScaled (56742856683278077/62500000000000000:ℚ) (8685192050210,8686950237885)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013), powerIntervalFromScaled (617281638779/411159552000:ℚ) (24249963261515,24348702015839)⟩,⟨powerIntervalFromScaled (532508183871393559/1000000000000000000:ℚ) (3988300619860,3993568340078), powerIntervalFromScaled (140260300435378127/250000000000000000:ℚ) (4303826308861,4309039642439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23810111993820,23905052490105), powerIntervalFromScaled (81777010379/54821273600:ℚ) (23912610887483,24008433160564)⟩,⟨powerIntervalFromScaled (498065275474693559/1000000000000000000:ℚ) (3617651707725,3622937268004), powerIntervalFromScaled (131753579053503127/250000000000000000:ℚ) (3928420919897,3933694998502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27730860893592,27860909802148)⟩,⟨powerIntervalFromScaled (878188770359193559/1000000000000000000:ℚ) (8273909376707,8276160801001), powerIntervalFromScaled (228065495093103127/250000000000000000:ℚ) (8746328861781,8748011312777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (617281638779/411159552000:ℚ) (24249963261515,24348702015839), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24345589121078,24445158543950)⟩,⟨powerIntervalFromScaled (3339369597104563/6250000000000000:ℚ) (4007882336740,4013147696629), powerIntervalFromScaled (562957458827951877/1000000000000000000:ℚ) (4325286038955,4330494438892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81777010379/54821273600:ℚ) (23912610887483,24008433160564), powerIntervalFromScaled (614534926811/411159552000:ℚ) (24015348148142,24112056288463)⟩,⟨powerIntervalFromScaled (3128524363334563/6250000000000000:ℚ) (3644155666893,3649441698597), powerIntervalFromScaled (529647233279251877/1000000000000000000:ℚ) (3957082512118,3962353709553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27730860893592,27860909802148), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766)⟩,⟨powerIntervalFromScaled (344683163572043/390625000000000:ℚ) (8331696596731,8333880456701), powerIntervalFromScaled (916623433109551877/1000000000000000000:ℚ) (8807392626459,8808998819490)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24345589121078,24445158543950), powerIntervalFromScaled (7288381493/4837171200:ℚ) (24441418722674,24541822327425)⟩,⟨powerIntervalFromScaled (134016899009708797/250000000000000000:ℚ) (4027247709142,4032510599686), powerIntervalFromScaled (282425568761867961/500000000000000000:ℚ) (4346525862673,4351729229015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (24015348148142,24112056288463), powerIntervalFromScaled (1231484551559/822319104000:ℚ) (24118323860190,24215921964416)⟩,⟨powerIntervalFromScaled (125760874686308797/250000000000000000:ℚ) (3670517916121,3675804142145), powerIntervalFromScaled (266130550611417961/500000000000000000:ℚ) (3985601462223,3990869496980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766), powerIntervalFromScaled (65905303627/41115955200:ℚ) (27970727264271,28103011323495)⟩,⟨powerIntervalFromScaled (221643528506933797/250000000000000000:ℚ) (8389404278685,8391520093663), powerIntervalFromScaled (460485018565367961/500000000000000000:ℚ) (8868381243883,8869910666746)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (7288381493/4837171200:ℚ) (24441418722674,24541822327425), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239)⟩,⟨powerIntervalFromScaled (13445338400416059/25000000000000000:ℚ) (4046395242355,4051655559880), powerIntervalFromScaled (283361103185716463/500000000000000000:ℚ) (4367544196568,4372742435126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1231484551559/822319104000:ℚ) (24118323860190,24215921964416), powerIntervalFromScaled (51412468729/34263296000:ℚ) (24221538107884,24320030278888)⟩,⟨powerIntervalFromScaled (12637601244206059/25000000000000000:ℚ) (3696736626540,3702022776162), powerIntervalFromScaled (267427945268166463/500000000000000000:ℚ) (4013975867487,4019240464824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (27970727264271,28103011323495), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046)⟩,⟨powerIntervalFromScaled (22268609754408559/25000000000000000:ℚ) (8447030402624,8449077700666), powerIntervalFromScaled (462650882276066463/500000000000000000:ℚ) (8929292626226,8930744775782)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239), powerIntervalFromScaled (621743215031/411159552000:ℚ) (24633689416262,24735771944262)⟩,⟨powerIntervalFromScaled (107907385247287543/200000000000000000:ℚ) (4065323459608,4070581105725), powerIntervalFromScaled (284285317024517129/500000000000000000:ℚ) (4388339475038,4393532497325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (24221538107884,24320030278888), powerIntervalFromScaled (72724349849/48371712000:ℚ) (24324990975347,24424381322206)⟩,⟨powerIntervalFromScaled (101589104756947543/200000000000000000:ℚ) (3722809987005,3728095795848), powerIntervalFromScaled (268715785921717129/500000000000000000:ℚ) (4042203842731,4047464734633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046), powerIntervalFromScaled (110275274003/68526592000:ℚ) (28211712255784,28346251479963)⟩,⟨powerIntervalFromScaled (178979940255727543/200000000000000000:ℚ) (8504572961087,8506551278946), powerIntervalFromScaled (464809293809567129/500000000000000000:ℚ) (8990124698095,8991499080240)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (621743215031/411159552000:ℚ) (24633689416262,24735771944262), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24730130640158,24833057919264)⟩,⟨powerIntervalFromScaled (54123773759055571/100000000000000000:ℚ) (4084030901983,4089285783523), powerIntervalFromScaled (570396389368650069/1000000000000000000:ℚ) (4408910150232,4414097873405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72724349849/48371712000:ℚ) (24324990975347,24424381322206), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24428682546566,24528975184548)⟩,⟨powerIntervalFromScaled (51036789349905571/100000000000000000:ℚ) (3748736203914,3754021413905), powerIntervalFromScaled (539988115897050069/1000000000000000000:ℚ) (4070283520130,4075540445269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110275274003/68526592000:ℚ) (28211712255784,28346251479963), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618)⟩,⟨powerIntervalFromScaled (89904002154275571/100000000000000000:ℚ) (8562029958977,8563938842077), powerIntervalFromScaled (933920478704050069/1000000000000000000:ℚ) (9050875396396,9052171526039)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24730130640158,24833057919264), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760)⟩,⟨powerIntervalFromScaled (534906984919990071/1000000000000000000:ℚ) (4014535227324,4019799753997), powerIntervalFromScaled (72746194195069777/125000000000000000:ℚ) (4540005189530,4545155931716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24428682546566,24528975184548), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24636782135551,24738891726320)⟩,⟨powerIntervalFromScaled (504762175560790071/1000000000000000000:ℚ) (3688825314373,3694111515265), powerIntervalFromScaled (69129183827069777/125000000000000000:ℚ) (4214513787940,4219745995873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788)⟩,⟨powerIntervalFromScaled (895156369119590071/1000000000000000000:ℚ) (8508131312197,8510105346047), powerIntervalFromScaled (118808643720419777/125000000000000000:ℚ) (9285768520423,9286756619346)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760), powerIntervalFromScaled (313660092673/205579776000:ℚ) (25117936250809,25224277910823)⟩,⟨powerIntervalFromScaled (269054636349368967/500000000000000000:ℚ) (4049641381710,4054901250111), powerIntervalFromScaled (585548966542662883/1000000000000000000:ℚ) (4580794846835,4585932966660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24636782135551,24738891726320), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24845837544058,24949780622808)⟩,⟨powerIntervalFromScaled (254712484567218967/500000000000000000:ℚ) (3738637517483,3743922991447), powerIntervalFromScaled (558099237741162883/1000000000000000000:ℚ) (4270945323352,4276165918079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167)⟩,⟨powerIntervalFromScaled (451637822305768967/500000000000000000:ℚ) (8620935246826,8622772370921), powerIntervalFromScaled (959055073677062883/1000000000000000000:ℚ) (9408381064148,9409204974578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (25117936250809,25224277910823), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922)⟩,⟨powerIntervalFromScaled (541220644183193181/1000000000000000000:ℚ) (4083842755080,4089097665038), powerIntervalFromScaled (294518612295215059/500000000000000000:ℚ) (4620655940308,4625781221367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24845837544058,24949780622808), powerIntervalFromScaled (39163026031/25697472000:ℚ) (25055849439179,25161642590361)⟩,⟨powerIntervalFromScaled (514010773508093181/1000000000000000000:ℚ) (3787831681053,3793115501728), powerIntervalFromScaled (281544014467165059/500000000000000000:ℚ) (4326749485088,4331957542999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691)⟩,⟨powerIntervalFromScaled (911334408717393181/1000000000000000000:ℚ) (8733359368405,8735057937455), powerIntervalFromScaled (483790437483665059/500000000000000000:ℚ) (9530634302649,9531292224312)⟩⟩])

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25509010149314,25618823024905)⟩,⟨powerIntervalFromScaled (544240872929518233/1000000000000000000:ℚ) (4117128636759,4122378326104), powerIntervalFromScaled (148108520963307311/250000000000000000:ℚ) (4659576808517,4664689077328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (25055849439179,25161642590361), powerIntervalFromScaled (629023114433/411159552000:ℚ) (25266818485894,25374478343086)⟩,⟨powerIntervalFromScaled (518519376570618233/1000000000000000000:ℚ) (3836394348768,3841675637515), powerIntervalFromScaled (141999903917832311/250000000000000000:ℚ) (4381912058642,4387106708313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636)⟩,⟨powerIntervalFromScaled (919332461246918233/1000000000000000000:ℚ) (8845388346203,8846946782519), powerIntervalFromScaled (244011584481582311/250000000000000000:ℚ) (9652512245808,9653002449803)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25509010149314,25618823024905), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017)⟩,⟨powerIntervalFromScaled (547169734376028271/1000000000000000000:ℚ) (4149488593807,4154732837351), powerIntervalFromScaled (23829572100038771/40000000000000000:ℚ) (4697546062931,4702645187924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (25266818485894,25374478343086), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25478745347082,25588288592863)⟩,⟨powerIntervalFromScaled (522950568034028271/1000000000000000000:ℚ) (3884312328335,3889590253554), powerIntervalFromScaled (22913350855422771/40000000000000000:ℚ) (4436419087693,4441599509208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640)⟩,⟨powerIntervalFromScaled (927269603794128271/1000000000000000000:ℚ) (8957007034714,8958423827772), powerIntervalFromScaled (39378049950530771/40000000000000000:ℚ) (9773999086958,9774319915340)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017), powerIntervalFromScaled (12724866757/8223191040:ℚ) (25903356507555,26016697741901)⟩,⟨powerIntervalFromScaled (11000140116202743/20000000000000000:ℚ) (4180912468823,4186151077330), powerIntervalFromScaled (299476320344620263/500000000000000000:ℚ) (4734552585737,4739638476235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25478745347082,25588288592863), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25691630683542,25803074049363)⟩,⟨powerIntervalFromScaled (10546082788028743/20000000000000000:ℚ) (3931572687060,3936846463491), powerIntervalFromScaled (288795135717720263/500000000000000000:ℚ) (4490256869918,4495422294178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720)⟩,⟨powerIntervalFromScaled (18702912794104743/20000000000000000:ℚ) (9068200470420,9069474176436), powerIntervalFromScaled (496397697785570263/500000000000000000:ℚ) (9895079199763,9895229065130)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (25903356507555,26016697741901), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616)⟩,⟨powerIntervalFromScaled (552752466338656541/1000000000000000000:ℚ) (4211390377913,4216623197072), powerIntervalFromScaled (150518465131680017/250000000000000000:ℚ) (4770585527806,4775658133007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25691630683542,25803074049363), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25905475154003,26018835420062)⟩,⟨powerIntervalFromScaled (531579883937356541/1000000000000000000:ℚ) (3978162747665,3983431635686), powerIntervalFromScaled (145567223267830017/250000000000000000:ℚ) (4543411953003,4548561661035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292)⟩,⟨powerIntervalFromScaled (942960374049356541/1000000000000000000:ℚ) (9178953868718,9180083110203), powerIntervalFromScaled (250269642073580017/250000000000000000:ℚ) (10015714520291,10015737135230)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616), powerIntervalFromScaled (320352457051/205579776000:ℚ) (26300979473328,26417906516643)⟩,⟨powerIntervalFromScaled (555405896857322763/1000000000000000000:ℚ) (4240912708805,4246139618184), powerIntervalFromScaled (605102726042053797/1000000000000000000:ℚ) (4805634306797,4810693614733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25905475154003,26018835420062), powerIntervalFromScaled (12523174631/8061952000:ℚ) (26120279415139,26235573410258)⟩,⟨powerIntervalFromScaled (535777596638022763/1000000000000000000:ℚ) (4024070084318,4029333389238), powerIntervalFromScaled (586869415403553797/1000000000000000000:ℚ) (4595871130861,4601004453114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186)⟩,⟨powerIntervalFromScaled (950713613589022763/1000000000000000000:ℚ) (9289252620941,9290236086264), powerIntervalFromScaled (1009300558696353797/1000000000000000000:ℚ) (10135761075969,10135957618798)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (320352457051/205579776000:ℚ) (26300979473328,26417906516643), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898)⟩,⟨powerIntervalFromScaled (557967080020898077/1000000000000000000:ℚ) (4269470119091,4274691031092), powerIntervalFromScaled (76004875394169447/125000000000000000:ℚ) (4839688605396,4844734641900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (26120279415139,26235573410258), powerIntervalFromScaled (320548302059/205579776000:ℚ) (26336044121583,26453288723080)⟩,⟨powerIntervalFromScaled (539897074201998077/1000000000000000000:ℚ) (4069282518865,4074539590206), powerIntervalFromScaled (73923952421444447/125000000000000000:ℚ) (4647621440036,4652737755673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666)⟩,⟨powerIntervalFromScaled (958405166750998077/1000000000000000000:ℚ) (9399082291493,9399918734437), powerIntervalFromScaled (127182645041269447/125000000000000000:ℚ) (10255353698559,10255725547603)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898), powerIntervalFromScaled (322583245177/205579776000:ℚ) (26701883170640,26822453778736)⟩,⟨powerIntervalFromScaled (560435800215389053/1000000000000000000:ℚ) (4297053534630,4302268393430), powerIntervalFromScaled (305441229818008497/500000000000000000:ℚ) (4872738369668,4877771197324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (26336044121583,26453288723080), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26552769925943,26671982059512)⟩,⟨powerIntervalFromScaled (543938115002589053/1000000000000000000:ℚ) (4113788117266,4119038348038), powerIntervalFromScaled (297917643856808497/500000000000000000:ℚ) (4698650156298,4703748892478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447)⟩,⟨powerIntervalFromScaled (966034843599589053/1000000000000000000:ℚ) (9508428615114,9509116854427), powerIntervalFromScaled (512780084253558497/500000000000000000:ℚ) (10374477523023,10375025987774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (322583245177/205579776000:ℚ) (26701883170640,26822453778736), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967)⟩,⟨powerIntervalFromScaled (56281184352982663/100000000000000000:ℚ) (4323654148062,4328862928553), powerIntervalFromScaled (30681643254670433/50000000000000000:ℚ) (4904773807549,4909793524636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26552769925943,26671982059512), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26770457478813,26891654118398)⟩,⟨powerIntervalFromScaled (54790051906012663/100000000000000000:ℚ) (4157575186210,4162818012182), powerIntervalFromScaled (30010010246825433/50000000000000000:ℚ) (4748944791384,4754025422542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712)⟩,⟨powerIntervalFromScaled (97360245580802663/100000000000000000:ℚ) (9617277494211,9617816413160), powerIntervalFromScaled (51679869013395433/50000000000000000:ℚ) (10493117850318,10493844171867)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967), powerIntervalFromScaled (324814033303/205579776000:ℚ) (27106071700023,27230343932864)⟩,⟨powerIntervalFromScaled (141273749432174851/250000000000000000:ℚ) (4349263417460,4354466124177), powerIntervalFromScaled (308144995463898209/500000000000000000:ℚ) (4935785387452,4940792126884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26770457478813,26891654118398), powerIntervalFromScaled (648340697929/411159552000:ℚ) (26989107428791,27112305596466)⟩,⟨powerIntervalFromScaled (137946022003774851/250000000000000000:ℚ) (4200632269900,4205867168865), powerIntervalFromScaled (302243078643998209/500000000000000000:ℚ) (4798493089939,4803555137054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131)⟩,⟨powerIntervalFromScaled (245276954158249851/250000000000000000:ℚ) (9725614996324,9726003542237), powerIntervalFromScaled (520786297177248209/500000000000000000:ℚ) (10611260144916,10612165496395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (324814033303/205579776000:ℚ) (27106071700023,27230343932864), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27309399051807,27435543964170)⟩,⟨powerIntervalFromScaled (283642526112706227/500000000000000000:ℚ) (4373873065102,4379069731147), powerIntervalFromScaled (77356701288866503/125000000000000000:ℚ) (4965763836982,4970757765237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (26989107428791,27112305596466), powerIntervalFromScaled (325377697933/205579776000:ℚ) (27208720422487,27333937188332)⟩,⟨powerIntervalFromScaled (277794312551106227/500000000000000000:ℚ) (4242948147021,4248174638051), powerIntervalFromScaled (76086616590891503/125000000000000000:ℚ) (4847283026566,4852326056430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876)⟩,⟨powerIntervalFromScaled (494275370444106227/500000000000000000:ℚ) (9833427351659,9833664535474), powerIntervalFromScaled (131185701397691503/125000000000000000:ℚ) (10728890032402,10729975519423)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27309399051807,27435543964170), powerIntervalFromScaled (327044821429/205579776000:ℚ) (27513549138816,27641581359111)⟩,⟨powerIntervalFromScaled (569381798056686627/1000000000000000000:ℚ) (4397475076374,4402665762330), powerIntervalFromScaled (621323498157048127/1000000000000000000:ℚ) (4994700141775,4999681457817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (27208720422487,27333937188332), powerIntervalFromScaled (217723364601/137053184000:ℚ) (27429297104539,27556549586524)⟩,⟨powerIntervalFromScaled (559313935124686627/1000000000000000000:ℚ) (4284511827850,4289729470549), powerIntervalFromScaled (612820320898348127/1000000000000000000:ℚ) (4895302803076,4900326427549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638)⟩,⟨powerIntervalFromScaled (995931044919386627/1000000000000000000:ℚ) (9940700950728,9940785846533), powerIntervalFromScaled (1057336232809748127/1000000000000000000:ℚ) (10845993297176,10847259958278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (327044821429/205579776000:ℚ) (27513549138816,27641581359111), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402)⟩,⟨powerIntervalFromScaled (142846256964179879/250000000000000000:ℚ) (4420061698777,4425246491619), powerIntervalFromScaled (623699431094363867/1000000000000000000:ℚ) (5022585544427,5027554478626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (217723364601/137053184000:ℚ) (27429297104539,27556549586524), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27650838117629,27780143481489)⟩,⟨powerIntervalFromScaled (140739956107254879/250000000000000000:ℚ) (4325312551524,4330520945271), powerIntervalFromScaled (616868113103063867/1000000000000000000:ℚ) (4942540845821,4947544721087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646)⟩,⟨powerIntervalFromScaled (250812136644829879/250000000000000000:ℚ) (10047354086629,10047422342063), powerIntervalFromScaled (1065124262918763867/1000000000000000000:ℚ) (10962555880220,10964004687312)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402), powerIntervalFromScaled (165195501809/102789888000:ℚ) (28130940865053,28264723155408)⟩,⟨powerIntervalFromScaled (277265205154500849/500000000000000000:ℚ) (4231164790867,4236393684312), powerIntervalFromScaled (646836461654571391/1000000000000000000:ℚ) (5296670730210,5301506326089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27650838117629,27780143481489), powerIntervalFromScaled (110069031269/68526592000:ℚ) (28096815697932,28230278513225)⟩,⟨powerIntervalFromScaled (273880987678900849/500000000000000000:ℚ) (4156041732656,4161284829177), powerIntervalFromScaled (643391997436271391/1000000000000000000:ℚ) (5255577571532,5260434482197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093)⟩,⟨powerIntervalFromScaled (495869469840100849/500000000000000000:ℚ) (9879723292293,9879894958107), powerIntervalFromScaled (1099179685723071391/1000000000000000000:ℚ) (11476818710705,11479092187369)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (28130940865053,28264723155408), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (278857043252537231/500000000000000000:ℚ) (4266646538109,4271868055340), powerIntervalFromScaled (651284525803188829/1000000000000000000:ℚ) (5349885690171,5354693004355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (28096815697932,28230278513225), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (277150784896487231/500000000000000000:ℚ) (4228617978171,4233847384678), powerIntervalFromScaled (651284525803188829/1000000000000000000:ℚ) (5349885690171,5354693004355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (502852476805037231/500000000000000000:ℚ) (10083207678221,10083327826330), powerIntervalFromScaled (1114671917934688829/1000000000000000000:ℚ) (11713195661135,11715859417331)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T18Pack4Fast.wy smallRowParametersB8T18Pack4Fast.wz smallRowParametersB8T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6236032273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5452864273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-24253/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6959218273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4603634273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-1799/50000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
